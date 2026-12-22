import OMAStatements.S_oeis_a332223

/-!
# Low binary digit restrictions for A332223

A factor 2 in the Doudna product comes only from a set digit before the
first zero digit. A proposed even quotient therefore forces a prefix of
ones in the binary expansion of the divisor sum. This holds for every
power of two dividing twice the input, not just the first two bits.
Source: https://oeis.org/A332223
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a332223_R1

open OMA.S_oeis_a332223

private theorem only_two (j : ℕ) (hj : 2 ∣ Nat.nth Nat.Prime j) : j = 0 := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have hp := Nat.nth_mem_of_infinite hi j
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hj
  apply Nat.nth_injective hi
  rw [Nat.nth_prime_zero_eq_two]
  exact eq.symm

private theorem bit_of_dvd {x r i : ℕ} (hi : i < r) (hd : 2^r ∣ D (1+x)) :
    x.testBit i = true := by
  let s := (Finset.range x.size).filter (fun j => x.testBit j = true)
  let t := s.filter (fun j => zerosBelow x j = 0)
  let w := s.filter (fun j => zerosBelow x j ≠ 0)
  let f := fun j => Nat.nth Nat.Prime (zerosBelow x j)
  have hdef : D (1+x) = ∏ j ∈ s, f j := by
    rw [D, show 1+x-1=x by omega]
  have split : (∏ j ∈ t, f j) * (∏ j ∈ w, f j) = D (1+x) := by
    rw [hdef]
    exact Finset.prod_filter_mul_prod_filter_not s (fun j => zerosBelow x j = 0) f
  have ht : (∏ j ∈ t, f j) = 2^t.card := by
    calc
      _ = ∏ _j ∈ t, (2 : ℕ) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hz := (Finset.mem_filter.mp hj).2
        simp only [f, hz, Nat.nth_prime_zero_eq_two]
      _ = _ := Finset.prod_const _
  have ho : ¬ 2 ∣ ∏ j ∈ w, f j := by
    intro hh
    obtain ⟨j,hj,dj⟩ := ((Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff f).mp hh
    exact (Finset.mem_filter.mp hj).2 (only_two _ dj)
  rw [ht] at split
  rw [← split] at hd
  have cp : Nat.Coprime (2^r) (∏ j ∈ w, f j) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr ho).pow_left _
  have hdiv : 2^r ∣ 2^t.card := cp.dvd_of_dvd_mul_right hd
  have hcard : r ≤ t.card :=
    (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp hdiv
  by_contra! hz
  have hz' : x.testBit i = false := Bool.eq_false_of_not_eq_true hz
  have subset : t ⊆ Finset.range i := by
    intro j hj
    rw [Finset.mem_range]
    obtain ⟨hs,hzero⟩ := Finset.mem_filter.mp hj
    have one := (Finset.mem_filter.mp hs).2
    by_contra! le
    rcases eq_or_lt_of_le le with e | lt
    · subst j
      rw [hz'] at one
      contradiction
    · have mem : i ∈ (Finset.range j).filter (fun k => x.testBit k = false) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr lt,hz'⟩
      have pos := Finset.card_pos.mpr ⟨i,mem⟩
      change ((Finset.range j).filter (fun k => x.testBit k = false)).card = 0 at hzero
      omega
  have hc := Finset.card_le_card subset
  rw [Finset.card_range] at hc
  omega

def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n →
  (∀ i : ℕ, 2^(i+1) ∣ 2*n → (∑ d ∈ (U n).divisors, d).testBit i = true) →
  ¬ (2 * n ∣ a n)

def H2 : Prop := ∀ n : ℕ, 1 < n → Even n →
  (∀ i : ℕ, 2^(i+1) ∣ 2*n → (∑ d ∈ (U n).divisors, d).testBit i = true) →
  ¬ (2 * n ∣ a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332223.main := by
  intro h1 h2 n hn hfail
  have ne : n ≠ 1 := by
    intro e
    subst n
    have h : a 1 = 1 := by simp [a]
    rw [h] at hfail
    exact (by decide : ¬ 2 * 1 ∣ 1) hfail
  have hbits (i : ℕ) (hi : 2^(i+1) ∣ 2*n) :
      (∑ d ∈ (U n).divisors, d).testBit i = true := by
    apply bit_of_dvd (r:=i+1) (by omega)
    simpa only [a, if_neg ne] using dvd_trans hi hfail
  rcases Nat.even_or_odd n with he | ho
  · exact h2 n (by omega) he hbits hfail
  · exact h1 n (by omega) ho hbits hfail

end OMA.R_oeis_a332223_R1
