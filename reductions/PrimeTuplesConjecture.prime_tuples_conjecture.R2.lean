import FormalConjectures.Paper.PrimeTuples
import Mathlib

/-!
# A parity criterion at the cube-root sieve threshold

At scale t retain indices above t for which all form values are at most t³
and have no prime divisor at most t. Every retained value is a prime or
a product of two primes, including squares. On this support the negative
of the factor-parity sign encodes primality exactly.

The two inputs concern the existence of survivors and a one-sided bound on
each nonconstant parity moment separately. Expanding the product of the
indicators gives a finite lower bound for the all-prime cell. The argument
allows coincident forms and does not require independence of the signs.
-/

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R2

open Finset Filter ArithmeticFunction
open scoped Classical

variable {k : ℕ}

/-- Simultaneous rough values at arbitrarily large scales. -/
def H1 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    ∃ᶠ t : ℕ in atTop,
      ((Ioc t (t ^ 3)).filter fun n => ∀ i : Fin k,
        let m : ℕ := a i * n + b i
        1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p).Nonempty

/-- A nonempty subset of forms has signed average bounded below by
-1/2^k on the sifted set, eventually. Empty sets impose no condition. -/
def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬ p ∣ ∏ i, (a i * n + b i)) →
    ∀ s : Finset (Fin k), s.Nonempty →
      ∀ᶠ t : ℕ in atTop,
        let B := (Ioc t (t ^ 3)).filter fun n => ∀ i : Fin k,
          let m : ℕ := a i * n + b i
          1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p
        (-(B.card : ℤ)) ≤ 2 ^ k * ∑ n ∈ B, ∏ i ∈ s, -liouville (a i * n + b i)

/-- A third prime factor would force the value strictly above the cap. -/
lemma factor_pair {t m : ℕ}
    (h : 1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p) (hc : ¬ m.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p * q := by
  obtain ⟨hm, hcap, hs⟩ := h
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd m
  have hq0 : q ≠ 0 := by
    intro e
    rw [e, mul_zero] at hq
    omega
  have hq1 : q ≠ 1 := by
    intro e
    rw [e, mul_one] at hq
    exact hc (hq.symm ▸ hp : Nat.Prime m)
  refine ⟨m.minFac, q, hp, ?_, hq⟩
  by_contra hn
  have hdiv : q ∣ m := ⟨m.minFac, hq.trans (Nat.mul_comm _ _)⟩
  have hx := hs m.minFac hp (Nat.minFac_dvd m)
  have hy := hs q.minFac (Nat.minFac_prime hq1) ((Nat.minFac_dvd q).trans hdiv)
  have hy2 := (Nat.pow_lt_pow_left hy (by decide : 2 ≠ 0)).trans_le
    (Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hq0) hn)
  have hlt : t ^ 3 < m := calc
    t ^ 3 = t * t ^ 2 := by ring
    _ ≤ m.minFac * t ^ 2 := Nat.mul_le_mul_right _ hx.le
    _ < m.minFac * q := Nat.mul_lt_mul_of_pos_left hy2 hp.pos
    _ = m := hq.symm
  exact hlt.not_ge hcap

lemma parity_indicator {t m : ℕ}
    (h : 1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p) :
    (1 : ℤ) + -liouville m = if m.Prime then 2 else 0 := by
  rw [liouville_apply (show m ≠ 0 from ne_of_gt (lt_trans Nat.zero_lt_one h.1))]
  split
  · rename_i hp
    rw [cardFactors_apply_prime hp]
    norm_num
  · rename_i hc
    obtain ⟨p, q, hp, hq, e⟩ := factor_pair h hc
    rw [e, cardFactors_mul hp.ne_zero hq.ne_zero, cardFactors_apply_prime hp,
      cardFactors_apply_prime hq]
    norm_num

/-- Fourier expansion of the all-prime cell on any sifted finite set. -/
lemma expansion (a : Fin k → ℕ+) (b : Fin k → ℕ) (B : Finset ℕ) {t : ℕ}
    (hB : ∀ n ∈ B, ∀ i : Fin k,
      let m : ℕ := a i * n + b i
      1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p) :
    ∑ s ∈ (univ : Finset (Fin k)).powerset, (∑ n ∈ B, ∏ i ∈ s, -liouville (a i * n + b i)) =
      (2 : ℤ) ^ k * (B.filter fun n => ∀ i, (a i * n + b i).Prime).card := by
  rw [sum_comm, ← sum_boole, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [← prod_one_add]
  split
  · rename_i hall
    rw [mul_one]
    calc
      _ = ∏ _i : Fin k, (2 : ℤ) := prod_congr rfl fun i _ => by
        rw [parity_indicator (hB n hn i), if_pos (hall i)]
      _ = _ := by simp
  · rename_i hbad
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    rw [mul_zero]
    exact prod_eq_zero (mem_univ i) ((parity_indicator (hB n hn i)).trans (if_neg hi))

/-- A loss of at most one survivor count per nonempty scaled moment
leaves a fraction at least 1/4^k in the all-prime cell. -/
lemma prime_count (a : Fin k → ℕ+) (b : Fin k → ℕ) (B : Finset ℕ) {t : ℕ}
    (hB : ∀ n ∈ B, ∀ i : Fin k,
      let m : ℕ := a i * n + b i
      1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p)
    (h : ∀ s : Finset (Fin k), s.Nonempty →
      -(B.card : ℤ) ≤ 2 ^ k * (∑ n ∈ B, ∏ i ∈ s, -liouville (a i * n + b i))) :
    (B.card : ℤ) ≤ 4 ^ k * (B.filter fun n => ∀ i, (a i * n + b i).Prime).card := by
  let M := fun s : Finset (Fin k) => ∑ n ∈ B, ∏ i ∈ s, -liouville (a i * n + b i)
  let S := (univ : Finset (Fin k)).powerset
  have he : (∅ : Finset (Fin k)) ∈ S := mem_powerset.mpr (empty_subset _)
  have hcard : ((S.erase ∅).card : ℤ) = 2 ^ k - 1 := by
    rw [card_erase_of_mem he, Nat.cast_sub (card_pos.mpr ⟨_, he⟩)]
    simp [S]
  have hsum := sum_le_sum (s := S.erase ∅)
    (fun s hs => h s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1))
  rw [sum_const, nsmul_eq_mul, hcard, ← mul_sum] at hsum
  have heq := sum_erase_add S M he
  have he0 : M ∅ = B.card := by simp [M]
  rw [he0] at heq
  unfold S M at heq
  rw [expansion a b B hB] at heq
  rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_pow, mul_assoc, ← heq]
  linarith

theorem main : H1 → H2 → type_of% @PrimeTuplesConjecture.prime_tuples_conjecture := by
  intro h1 h2 k hk a b hab
  let survivors := fun t : ℕ => (Ioc t (t ^ 3)).filter fun n => ∀ i : Fin k,
        let m : ℕ := a i * n + b i
        1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p
  have hev : ∀ᶠ t : ℕ in atTop, ∀ s : Finset (Fin k), s.Nonempty →
      -((survivors t).card : ℤ) ≤
        2 ^ k * (∑ n ∈ survivors t, ∏ i ∈ s, -liouville (a i * n + b i)) := by
    refine eventually_all.mpr fun s => ?_
    by_cases hs : s.Nonempty
    · exact (h2 hk a b hab s hs).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ h => (hs h).elim
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨t, ht, hm, hN⟩ :=
    ((h1 hk a b hab).and_eventually (hev.and (eventually_ge_atTop N))).exists
  have hs (n : ℕ) (hn : n ∈ survivors t) :
      n ∈ Ioc t (t ^ 3) ∧ ∀ i : Fin k,
        let m : ℕ := a i * n + b i
        1 < m ∧ m ≤ t ^ 3 ∧ ∀ p : ℕ, p.Prime → p ∣ m → t < p := by
    exact mem_filter.mp hn
  have hcount := prime_count a b (survivors t) (fun n hn => (hs n hn).2) hm
  have hpos : (0 : ℤ) < (survivors t).card := by exact_mod_cast card_pos.mpr ht
  have hex : ((survivors t).filter fun n => ∀ i, (a i * n + b i).Prime).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, mul_zero] at hcount
    exact hpos.not_ge hcount
  obtain ⟨n, hn⟩ := hex
  obtain ⟨hmem, hp⟩ := mem_filter.mp hn
  exact ⟨n, hp, hN.trans_lt (mem_Ioc.mp (hs n hmem).1).1⟩

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R2
