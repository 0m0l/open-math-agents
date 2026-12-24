import OMAStatements.S_oeis_a160023

/-!
# A160023 by two oscillating factor counts and a marked divisor sum

Credit: @lings520

Let X = floor (t^(9/2)). In (X, 2X] use prime inputs p with
n = p^4 + 2482 free of prime factors up to t. Write B for their
number and k for the number of prime factors of n with multiplicity.

H1 is an ordinary lower sieve problem. See P.-H. Kao, arXiv:1606.03505,
section 5, with a sifting exponent just above 1/18 and below 1/16
relative to the quartic. H2, H3 and H4 are open estimates.
H2 tests the parity of k. H3 tests the imaginary part of i^k.
H4 counts occurrences of a factor q with t*q^4 < n whose cofactor
has a multiple of four factors. The range is q = O(X^(17/18)).

A composite with k = 1 mod 4 has at least five factors. Its two
smallest factors, even if equal, both contribute to H4. The sign
bounds and the marked sum then force at least B/100 prime outputs.
-/

namespace OMA.R_oeis_a160023_R3

open Finset

/-- Nonemptiness with sifting limit of order X^(2/9). -/
def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let X := Nat.sqrt (t ^ 9)
    0 < ((Ioc X (2 * X)).filter fun p =>
      p.Prime ∧ t < (p ^ 4 + 2482).minFac).card

/-- A one-sided Liouville bound on an unbounded sequence of scales. -/
def H2 : Prop :=
  ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
    let X := Nat.sqrt (t ^ 9)
    let B := (Ioc X (2 * X)).filter fun p => p.Prime ∧ t < (p ^ 4 + 2482).minFac
    12 * B.card ≤ 25 * (B.filter fun p =>
      (p ^ 4 + 2482).primeFactorsList.length % 2 = 1).card

/-- A bound on the imbalance of the two odd classes modulo four. -/
def H3 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let X := Nat.sqrt (t ^ 9)
    let B := (Ioc X (2 * X)).filter fun p => p.Prime ∧ t < (p ^ 4 + 2482).minFac
    let k : ℕ → ℕ := fun p => (p ^ 4 + 2482).primeFactorsList.length
    100 * (B.filter fun p => k p % 4 = 3).card ≤
      100 * (B.filter fun p => k p % 4 = 1).card + 17 * B.card

/-- A first moment over small prime factors with a cofactor restriction. -/
def H4 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    let X := Nat.sqrt (t ^ 9)
    let B := (Ioc X (2 * X)).filter fun p => p.Prime ∧ t < (p ^ 4 + 2482).minFac
    100 * (∑ p ∈ B,
      let n := p ^ 4 + 2482
      (n.primeFactorsList.filter fun q =>
        decide (t * q ^ 4 < n ∧ (n / q).primeFactorsList.length % 4 = 0)).length)
      ≤ 29 * B.card

lemma peel {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactorsList = n.minFac :: (n / n.minFac).primeFactorsList := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 j]
  exact Nat.primeFactorsList_add_two j

lemma min_power {m : ℕ} (hm : 2 ≤ m) :
    m.minFac ^ m.primeFactorsList.length ≤ m := by
  have h (l : List ℕ) (hl : ∀ q ∈ l, m.minFac ≤ q) :
      m.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hl q (by simp)) (ih fun r hr => hl r (by simp [hr]))
  exact (h m.primeFactorsList fun _ hq =>
    Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (Nat.dvd_of_mem_primeFactorsList hq)).trans_eq (Nat.prod_primeFactorsList (by omega))

lemma cofactor_length {n q : ℕ} (hn : 2 ≤ n) (hq : q ∈ n.primeFactorsList) :
    n.primeFactorsList.length = (n / q).primeFactorsList.length + 1 := by
  have hq' := Nat.prime_of_mem_primeFactorsList hq
  have he : n / q * q = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactorsList hq)
  have hd : n / q ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    omega
  have h := (Nat.perm_primeFactorsList_mul hd hq'.ne_zero).length_eq
  rwa [he, List.length_append, Nat.primeFactorsList_prime hq', List.length_singleton] at h

/-- For a composite in the first residue class both leading factors are marks. -/
lemma two_marks {n t : ℕ} (hn : 2 ≤ n) (ht : t < n.minFac)
    (hr : n.primeFactorsList.length % 4 = 1) (hc : ¬n.Prime) :
    2 ≤ (n.primeFactorsList.filter fun q =>
      decide (t * q ^ 4 < n ∧ (n / q).primeFactorsList.length % 4 = 0)).length := by
  let m := n / n.minFac
  have hh : n.minFac * m = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hm : 2 ≤ m := hp.two_le.trans (Nat.minFac_le_div (by omega) hc)
  have hm' := Nat.minFac_prime (show m ≠ 1 by omega)
  have e : n.primeFactorsList =
      n.minFac :: m.minFac :: (m / m.minFac).primeFactorsList :=
    (peel hn).trans (congrArg (List.cons n.minFac) (peel hm))
  have hm4 : 4 ≤ m.primeFactorsList.length := by
    have hr' := hr
    rw [peel hn, List.length_cons] at hr'
    have hnz := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil m).mpr hm)
    change (m.primeFactorsList.length + 1) % 4 = 1 at hr'
    omega
  have hpow : m.minFac ^ 4 ≤ m :=
    (Nat.pow_le_pow_right hm'.pos hm4).trans (min_power hm)
  have hs : t * m.minFac ^ 4 < n := calc
    _ ≤ t * m := Nat.mul_le_mul_left _ hpow
    _ < n.minFac * m := Nat.mul_lt_mul_of_pos_right ht (by omega)
    _ = n := hh
  have hq : n.minFac ≤ m.minFac :=
    Nat.minFac_le_of_dvd hm'.two_le ((Nat.minFac_dvd m).trans
      (show m ∣ n from ⟨n.minFac, (Nat.mul_comm m n.minFac).trans hh |>.symm⟩))
  let test := fun q : ℕ =>
    decide (t * q ^ 4 < n ∧ (n / q).primeFactorsList.length % 4 = 0)
  have mark (q : ℕ) (hq' : q ∈ n.primeFactorsList) (hle : q ≤ m.minFac) :
      test q = true := by
    have hl := cofactor_length hn hq'
    apply decide_eq_true
    exact ⟨lt_of_le_of_lt (Nat.mul_le_mul_left t (Nat.pow_le_pow_left hle 4)) hs, by omega⟩
  have first := mark n.minFac (by rw [e]; simp) hq
  have second := mark m.minFac (by rw [e]; simp) le_rfl
  change 2 ≤ (n.primeFactorsList.filter test).length
  rw [e, List.filter_cons_of_pos first, List.filter_cons_of_pos second,
    List.length_cons, List.length_cons]
  omega

lemma odd_classes (B : Finset ℕ) (k : ℕ → ℕ) :
    (B.filter fun p => k p % 2 = 1).card =
      (B.filter fun p => k p % 4 = 1).card + (B.filter fun p => k p % 4 = 3).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> omega

lemma sieve_count (B : Finset ℕ) (t : ℕ)
    (hB : ∀ p ∈ B, t < (p ^ 4 + 2482).minFac) :
    2 * (B.filter fun p => (p ^ 4 + 2482).primeFactorsList.length % 4 = 1).card ≤
      (∑ p ∈ B,
        let n := p ^ 4 + 2482
        (n.primeFactorsList.filter fun q =>
          decide (t * q ^ 4 < n ∧ (n / q).primeFactorsList.length % 4 = 0)).length) +
      2 * (B.filter fun p => (p ^ 4 + 2482).Prime).card := by
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  by_cases hr : (p ^ 4 + 2482).primeFactorsList.length % 4 = 1
  · by_cases hc : (p ^ 4 + 2482).Prime
    · simp only [if_pos hr, if_pos hc, mul_one]
      omega
    · rw [if_pos hr, if_neg hc, mul_one, mul_zero, add_zero]
      exact two_marks (by omega) (hB p hp) hr hc
  · rw [if_neg hr, mul_zero]
    exact Nat.zero_le _

lemma quantitative_gap {b o a d m g : ℕ}
    (ho : 12 * b ≤ 25 * o) (hd : 100 * d ≤ 100 * a + 17 * b)
    (hm : 100 * m ≤ 29 * b) (he : o = a + d) (hg : 2 * a ≤ m + 2 * g) :
    b ≤ 100 * g := by omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a160023.main := by
  rintro ⟨T₁, h₁⟩ h₂ ⟨T₃, h₃⟩ ⟨T₄, h₄⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t, ht, ho⟩ := h₂ (N + T₁ + T₃ + T₄ + 1)
  let X := Nat.sqrt (t ^ 9)
  let B := (Ioc X (2 * X)).filter fun p => p.Prime ∧ t < (p ^ 4 + 2482).minFac
  have hb : 0 < B.card := h₁ t (by omega)
  have hcount := sieve_count B t fun _ hp => (mem_filter.mp hp).2.2
  have gap : B.card ≤ 100 * (B.filter fun p => (p ^ 4 + 2482).Prime).card :=
    quantitative_gap ho (h₃ t (by omega)) (h₄ t (by omega))
      (odd_classes B (fun p => (p ^ 4 + 2482).primeFactorsList.length)) hcount
  have hg : 0 < (B.filter fun p => (p ^ 4 + 2482).Prime).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hg
  obtain ⟨hpB, hf⟩ := mem_filter.mp hp
  obtain ⟨hpX, hpp, _⟩ := mem_filter.mp hpB
  have hx : t ≤ X := Nat.le_sqrt'.mpr (Nat.pow_le_pow_right (by omega) (by decide))
  have key : p ^ 4 + 7 ^ 4 + 3 ^ 4 = p ^ 4 + 2482 := by ring
  exact ⟨p, ⟨hpp, key.symm ▸ hf⟩, lt_trans (by omega : N < X) (mem_Ioc.mp hpX).1⟩

end OMA.R_oeis_a160023_R3
