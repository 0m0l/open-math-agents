import OMAReductions.R_PerfectNumbers_infinitely_many_even_perfect_R1
import Mathlib

/-!
For a prime exponent p, put M = 2^p - 1. If the least prime factor q
of a composite M exceeds its cube root, write M = q r with q ≤ r.
Both q and r are 1 modulo p. Consequently u = q + r lies in the progression
2^p modulo p², and the gap r - q is a multiple of p with cube below M².
Thus an upper bound on square hits in a short range controls the entire
composite contribution. Neither counting estimate is proved here.
-/

namespace OMA.R_PerfectNumbers_infinitely_many_even_perfect_R1_H1_R1

open Filter Finset
open scoped Classical

/-- A lower bound for a sieve stopping at the cube root, needed on
arbitrarily large blocks of exponents. -/
def H1 : Prop :=
  ∃ᶠ k : ℕ in atTop, 2 * k <
    ((Ioc (2^k) (4^k)).filter fun p : ℕ => p.Prime ∧
      ∀ q : ℕ, q.Prime → q^3 ≤ mersenne p → ¬ q ∣ mersenne p).card

/-- Count exponents with a square hit, without a primality condition
on either factor of the resulting difference of squares. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    ((Ioc (2^k) (4^k)).filter fun p : ℕ => p.Prime ∧
      ∃ u v w : ℕ, 0 < w ∧ u + p^2*w = 2^p ∧ (p*v)^3 < (mersenne p)^2 ∧
        4 * mersenne p + (p*v)^2 = u^2).card ≤ 2 * k

lemma progressions {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : q * r = mersenne p) (hr : 1 < r) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ q = p*i + 1 ∧ r = p*j + 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have h : q*r + 1 = 2^p := by rw [hm, succ_mersenne]
  have hpow : (2 : ZMod q)^p = 1 := by
    have hc := congrArg (fun n : ℕ => (n : ZMod q)) h
    push_cast at hc
    simpa using hc.symm
  have hne : (2 : ZMod q) ≠ 0 := fun he => by
    rw [he, zero_pow hp.ne_zero] at hpow
    exact zero_ne_one hpow
  have hord : orderOf (2 : ZMod q) = p := by
    apply orderOf_eq_prime hpow
    intro he
    have he' : (1 : ZMod q) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using he
    exact one_ne_zero (add_left_cancel he')
  have hd := ZMod.orderOf_dvd_card_sub_one hne
  rw [hord] at hd
  obtain ⟨i, hi⟩ := hd
  have hq' : q = p*i + 1 := by have := hq.one_lt; omega
  have hc := congrArg (fun n : ℕ => (n : ZMod p)) h
  rw [hq'] at hc
  push_cast at hc
  rw [ZMod.pow_card] at hc
  have hr' : (r : ZMod p) = 1 := by
    simpa [← one_add_one_eq_two] using hc
  have hd' : p ∣ r - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hr.le, hr', Nat.cast_one, sub_self]
  obtain ⟨j, hj⟩ := hd'
  refine ⟨i, j, ?_, ?_, hq', by omega⟩
  · by_contra! hi0
    rw [Nat.eq_zero_of_le_zero hi0, mul_zero] at hq'
    exact hq.ne_one hq'
  · by_contra! hj0
    rw [Nat.eq_zero_of_le_zero hj0, mul_zero] at hj
    omega

lemma square_hit {p : ℕ} (hp : p.Prime)
    (hs : ∀ q : ℕ, q.Prime → q^3 ≤ mersenne p → ¬ q ∣ mersenne p)
    (hc : ¬ (mersenne p).Prime) :
    ∃ u v w : ℕ, 0 < w ∧ u + p^2*w = 2^p ∧ (p*v)^3 < (mersenne p)^2 ∧
      4 * mersenne p + (p*v)^2 = u^2 := by
  let M := mersenne p
  let q := M.minFac
  let r := M / q
  have hM : 1 < M := one_lt_mersenne.mpr hp.one_lt
  have hq : q.Prime := Nat.minFac_prime hM.ne'
  have hd : q ∣ M := Nat.minFac_dvd _
  have hm : q * r = M := Nat.mul_div_cancel' hd
  have hqr : q ≤ r := Nat.minFac_le_div (by omega) hc
  have hr : 1 < r := hq.one_lt.trans_le hqr
  have ht : M < q^3 := lt_of_not_ge (fun h => hs q hq h hd)
  have hsmall : r < q^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [hm, ← pow_succ']
    exact ht
  obtain ⟨i, j, hi, hj, hqi, hrj⟩ := progressions hp hq hm hr
  have hgap : p*(j-i) + q = r := by
    rw [Nat.mul_sub]
    omega
  refine ⟨q+r, j-i, i*j, Nat.mul_pos hi hj, ?_, ?_, ?_⟩
  · rw [← succ_mersenne, ← show q*r = mersenne p from hm, hqi, hrj]
    ring
  · have hle : p*(j-i) ≤ r := by omega
    calc
      _ ≤ r^3 := Nat.pow_le_pow_left hle 3
      _ = r * r^2 := by ring
      _ < q^2 * r^2 := Nat.mul_lt_mul_of_pos_right hsmall (by positivity)
      _ = (mersenne p)^2 := by rw [← mul_pow, hm]
  · rw [← show q*r = mersenne p from hm, ← hgap]
    ring

theorem main : H1 → H2 → OMA.R_PerfectNumbers_infinitely_many_even_perfect_R1.H1 := by
  intro hs ht
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hlow, hupp⟩ := frequently_atTop.mp (hs.and_eventually ht) N
  obtain ⟨p, hp, hmiss⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hupp hlow)
  obtain ⟨hI, hprime, hpass⟩ := mem_filter.mp hp
  refine ⟨p, ?_, hk.trans_lt (Nat.lt_two_pow_self.trans (mem_Ioc.mp hI).1)⟩
  change (mersenne p).Prime
  by_contra hc
  exact hmiss (mem_filter.mpr ⟨hI, hprime, square_hit hprime hpass hc⟩)

end OMA.R_PerfectNumbers_infinitely_many_even_perfect_R1_H1_R1
