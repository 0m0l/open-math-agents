import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2
import Mathlib

/-
Credit: @rautej1. The six-prime normalization adapts the arguments of @Dugongue,
@adammcarter and contributors in #45425 using the lemmas of #48339. The
marked-prime erasure was proposed by @VestigeClub in desk note #265896.
@i-kacba reports a computer search for a seven-unit abundance gap in #304683.

The two hypotheses here are uniform gaps for explicitly specified finite
sets of primes. Neither mentions a unitary perfect number or a Fermat
exponent. In the branch containing 37, the proof removes all of 37, 19
and 5, changing both the permitted prime divisors and the target ratio.
-/

/-
# The normalized prime forest in the exponent-eleven case

Remove the six forced primes and cancel their dyadic contribution. The
second lemma identifies a positive binary exponent with no odd prime factors.
-/

namespace ForestNormalization

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)

theorem normalized {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (h11 : n.factorization 3 = 11) (ha : 12 ≤ padicValNat 2 n) :
    let a := padicValNat 2 n
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ 3 < q ∧ q ∉ ({7,17,67,83,331,661} : Finset ℕ)) ∧
      (2 ^ a + 1) * (∏ q ∈ Q, (q + 1)) = 2 ^ (a - 12) * 3 ^ 8 * ∏ q ∈ Q, q := by
  let a := padicValNat 2 n
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
  let Q := P \ {7,17,67,83,331,661}
  have hn0 := hn.2.ne'
  have hsimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp h2 h3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun hle =>
      h3 ((hsingle p).mp ⟨hprime, h2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [h11, Nat.factorization_def n Nat.prime_two] at balance
  change (2 ^ a + 1) * (1 + 3 ^ 11) * (∏ p ∈ P, (p + 1)) =
    2 ^ (a + 1) * 3 ^ 11 * (∏ p ∈ P, p) at balance
  obtain ⟨shift, _, _, _, _, _, seed, _⟩ := facts hP
    (prime_dvd_prime_pow (e := 11) Nat.prime_three) balance
  have stripped := E1052Strip.strip_eleven (E1052Strip.forced_fixed shift seed) balance
  change (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
    2 ^ (a + 1) * 6561 * (∏ q ∈ Q, q) at stripped
  refine ⟨Q, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqP, habsent⟩ := mem_sdiff.mp hq
    obtain ⟨hqp, hq2⟩ := hP q hqP
    have hq3 : q ≠ 3 := by simpa using (mem_filter.mp hqP).2
    exact ⟨hqp, by have := hqp.two_le; omega, habsent⟩
  · change (2 ^ a + 1) * _ = 2 ^ (a - 12) * 3 ^ 8 * _
    have ha' : 12 ≤ a := ha
    have hpow : 2 ^ (a + 1) = 8192 * 2 ^ (a - 12) := by
      rw [show (8192 : ℕ) = 2 ^ 13 by decide, ← pow_add]
      congr 1
      omega
    rw [hpow] at stripped
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8192)
    calc
      _ = (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) := by ring
      _ = _ := stripped
      _ = _ := by ring

theorem rank_zero {a : ℕ} (ha : 0 < a) (hm : a % 1048576 = 0)
    (hc : (a.primeFactors.erase 2).card = 0) : ∃ t : ℕ, 20 ≤ t ∧ a = 2 ^ t := by
  have hdiv : 2 ^ 20 ∣ a := Nat.dvd_of_mod_eq_zero hm
  have h2 : 2 ∣ a := (by decide : (2 : ℕ) ∣ 2 ^ 20).trans hdiv
  have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, ha.ne'⟩
  have hempty := Finset.card_eq_zero.mp hc
  have hprod := Nat.prod_primeFactors_pow_factorization ha.ne'
  rw [← Finset.mul_prod_erase _ (fun p : ℕ => p ^ a.factorization p) hmem,
    hempty, Finset.prod_empty, mul_one] at hprod
  exact ⟨a.factorization 2, (Nat.prime_two.pow_dvd_iff_le_factorization ha.ne').mp hdiv, hprod⟩

end ForestNormalization

namespace OMA.ForestErase

theorem erase_marked_prime {a r : ℕ} {Q : Finset ℕ} (ha : 12 ≤ a)
    (prime : ∀ q ∈ Q, q.Prime)
    (balance : (2 ^ a + 1) * (∏ q ∈ Q, (q + 1)) = 2 ^ (a - 12) * 3 ^ 8 * (∏ q ∈ Q, q))
    (hr : r ∈ Q) (hs : r ∣ 2 ^ a + 1) (h3 : r % 3 = 2) :
    let T := Q.erase r
    (∃ b : ℕ, (∏ q ∈ T, (q + 1)) ∣ 2 ^ b * 3 ^ 7 * (∏ q ∈ T, q)) ∧
      4096 * (2 ^ a + 1) * (r + 1) * (∏ q ∈ T, (q + 1)) =
        6561 * 2 ^ a * r * (∏ q ∈ T, q) := by
  dsimp only
  have hbal := balance
  rw [← Finset.mul_prod_erase Q (fun q : ℕ => q + 1) hr,
      ← Finset.mul_prod_erase Q (fun q : ℕ => q) hr] at hbal
  have hpos := (prime r hr).pos
  obtain ⟨k, hseed⟩ := hs
  obtain ⟨d, hd⟩ := (show 3 ∣ r + 1 by omega)
  constructor
  · refine ⟨a - 12, k * d, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0 < r * 3 by positivity)
    rw [hseed, hd] at hbal
    calc
      _ = 2 ^ (a - 12) * 3 ^ 8 * (r * (∏ q ∈ Q.erase r, q)) := by ring
      _ = r * k * (3 * d * (∏ q ∈ Q.erase r, (q + 1))) := hbal.symm
      _ = _ := by ring
  · have hpow : 4096 * 2 ^ (a - 12) = 2 ^ a := by
      rw [show (4096 : ℕ) = 2 ^ 12 by decide, ← pow_add, show 12 + (a - 12) = a by omega]
    calc
      _ = 4096 * ((2 ^ a + 1) * ((r + 1) * (∏ q ∈ Q.erase r, (q + 1)))) := by ring
      _ = 4096 * (2 ^ (a - 12) * 3 ^ 8 * (r * (∏ q ∈ Q.erase r, q))) := by rw [hbal]
      _ = 6561 * (4096 * 2 ^ (a - 12)) * r * (∏ q ∈ Q.erase r, q) := by ring
      _ = _ := by rw [hpow]

private lemma prime_divisor_two_mod_three (m : ℕ) :
    m % 3 = 2 → ∃ t, t.Prime ∧ t % 3 = 2 ∧ t ∣ m := by
  induction m using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_rfl⟩
  | mul a b ia ib =>
    intro h
    rw [Nat.mul_mod] at h
    by_cases ha : a % 3 = 2
    · obtain ⟨t, ht, h3, hd⟩ := ia ha
      exact ⟨t, ht, h3, dvd_mul_of_dvd_left hd _⟩
    · have hb : b % 3 = 2 := by
        by_contra hb
        rcases (show a % 3 = 0 ∨ a % 3 = 1 by omega) with h' | h' <;>
          rcases (show b % 3 = 0 ∨ b % 3 = 1 by omega) with h'' | h'' <;>
          simp [h', h''] at h
      obtain ⟨t, ht, h3, hd⟩ := ib hb
      exact ⟨t, ht, h3, dvd_mul_of_dvd_right hd _⟩

theorem exists_marked_prime {a t : ℕ} {Q : Finset ℕ} (ht : 20 ≤ t) (ha : a = 2 ^ t)
    (prime : ∀ q ∈ Q, q.Prime)
    (balance : (2 ^ a + 1) * (∏ q ∈ Q, (q + 1)) = 2 ^ (a - 12) * 3 ^ 8 * (∏ q ∈ Q, q)) :
    ∃ r ∈ Q, r % 3 = 2 ∧ r ∣ 2 ^ a + 1 ∧ a ≤ r := by
  have hap : 0 < a := ha ▸ pow_pos (by decide) _
  have he : Even a := ha ▸ even_two.pow_of_ne_zero (by omega)
  obtain ⟨k, hk⟩ := he
  have hres : 2 ^ a ≡ 1 [MOD 3] := by
    rw [show a = 2 * k by omega, pow_mul]
    simpa only [one_pow] using (show 2 ^ 2 ≡ 1 [MOD 3] by decide).pow k
  change 2 ^ a % 3 = 1 at hres
  obtain ⟨r, hr, hmod, hs⟩ := prime_divisor_two_mod_three (2 ^ a + 1) (by omega)
  have hr2 : r ≠ 2 := (even_two.pow_of_ne_zero hap.ne').add_one.ne_two_of_dvd_nat hs
  have hr3 : r ≠ 3 := by omega
  have hprod : r ∣ (∏ q ∈ Q, q) := by
    have hb := (dvd_mul_of_dvd_left hs (∏ q ∈ Q, (q + 1)))
    rw [balance] at hb
    rcases hr.dvd_mul.mp hb with hb | hb
    · rcases hr.dvd_mul.mp hb with h | h
      · exact False.elim (hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)))
      · exact False.elim (hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)))
    · exact hb
  obtain ⟨q, hq, hdiv⟩ := hr.prime.exists_mem_finset_dvd hprod
  have hQ : r ∈ Q := ((Nat.prime_dvd_prime_iff_eq hr (prime q hq)).mp hdiv) ▸ hq
  refine ⟨r, hQ, hmod, hs, ?_⟩
  rw [ha] at hs ⊢
  obtain ⟨b, hb⟩ := Nat.fermat_primeFactors_one_lt t r (by omega) hr hs
  have hbpos : 0 < b := by
    by_contra! h
    have hz : b = 0 := by omega
    have := hr.one_lt
    simp [hz] at hb
    omega
  have hfirst : 2 ^ t ≤ (2 : ℕ) ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsecond := Nat.mul_le_mul_right (2 ^ (t + 2)) (show 1 ≤ b by omega)
  rw [one_mul] at hsecond
  omega

end OMA.ForestErase

/-
# Removing the forced chain from 37

Every prime factor above 3 of a shift must occur in the forest. Hence 37
forces 19 through 38, and 19 forces 5 through 20. Removing all three nodes
uses one power of 3 and leaves 37 on the right of the divisibility relation.
-/

namespace UnitaryPerfect.Forest

theorem child_mem {T : Finset ℕ} {b e p q : ℕ}
    (primes : ∀ s ∈ T, Nat.Prime s)
    (budget : (∏ s ∈ T, (s + 1)) ∣ 2 ^ b * 3 ^ e * ∏ s ∈ T, s)
    (hp : p.Prime) (hlarge : 3 < p) (hq : q ∈ T) (hs : p ∣ q + 1) : p ∈ T := by
  have hd := hs.trans ((Finset.dvd_prod_of_mem (fun s : ℕ => s + 1) hq).trans budget)
  rcases hp.dvd_mul.mp hd with hbase | hprod
  · rcases hp.dvd_mul.mp hbase with htwo | hthree
    · exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))
        (hp.dvd_of_dvd_pow htwo))
    · exact False.elim ((Nat.not_dvd_of_pos_of_lt (by decide) hlarge) (hp.dvd_of_dvd_pow hthree))
  · obtain ⟨s, hsT, hps⟩ := (hp.prime.dvd_finsetProd_iff (fun s : ℕ => s)).mp hprod
    exact (Nat.prime_dvd_prime_iff_eq hp (primes s hsT)).mp hps ▸ hsT

theorem strip37 {T : Finset ℕ} (primes : ∀ q ∈ T, Nat.Prime q)
    (budget : ∃ b : ℕ, (∏ q ∈ T, (q + 1)) ∣ 2 ^ b * 3 ^ 7 * ∏ q ∈ T, q)
    (h37 : 37 ∈ T) :
    let U := T \ {5, 19, 37}
    19 ∈ T ∧ 5 ∈ T ∧
    (∏ q ∈ T, (q + 1)) = 4560 * (∏ q ∈ U, (q + 1)) ∧
    (∏ q ∈ T, q) = 3515 * (∏ q ∈ U, q) ∧
    ∃ b : ℕ, (∏ q ∈ U, (q + 1)) ∣ 2 ^ b * 3 ^ 6 * 37 * ∏ q ∈ U, q := by
  obtain ⟨b, hb⟩ := budget
  have h19 : 19 ∈ T := child_mem primes hb (by decide) (by decide) h37 (by decide)
  have h5 : 5 ∈ T := child_mem primes hb (by decide) (by decide) h19 (by decide)
  let U := T \ {5, 19, 37}
  have hsub : ({5, 19, 37} : Finset ℕ) ⊆ T := by
    simp [Finset.insert_subset_iff, h5, h19, h37]
  have split (f : ℕ → ℕ) :
      (∏ q ∈ T, f q) = (∏ q ∈ ({5, 19, 37} : Finset ℕ), f q) * ∏ q ∈ U, f q := by
    rw [Nat.mul_comm]
    exact (Finset.prod_sdiff hsub).symm
  have hshift : (∏ q ∈ T, (q + 1)) = 4560 * ∏ q ∈ U, (q + 1) := by
    simpa only [show (∏ q ∈ ({5, 19, 37} : Finset ℕ), (q + 1)) = 4560 by decide]
      using split (fun q => q + 1)
  have hprod : (∏ q ∈ T, q) = 3515 * ∏ q ∈ U, q := by
    simpa only [show (∏ q ∈ ({5, 19, 37} : Finset ℕ), q) = 3515 by decide]
      using split (fun q => q)
  refine ⟨h19, h5, hshift, hprod, b, ?_⟩
  rw [hshift, hprod] at hb
  have hcancel : 285 * (16 * ∏ q ∈ U, (q + 1)) ∣
      285 * (2 ^ b * 3 ^ 6 * 37 * ∏ q ∈ U, q) := by
    convert hb using 1 <;> ring
  exact (dvd_mul_left (∏ q ∈ U, (q + 1)) 16).trans
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 285) hcancel)

end UnitaryPerfect.Forest

namespace OMA.ForestGap

theorem strict_gap {D x r P : ℕ} (hD : 0 < D)
    (balance : 4096 * (x + 1) * (r + 1) * P = 6561 * x * r * D) :
    4096 * P < 6561 * D := by
  by_contra! h
  have hp : 0 < P := by omega
  have m := Nat.mul_le_mul_left (x * r) h
  nlinarith [Nat.zero_le (x * P), Nat.zero_le (r * P)]

theorem one_parameter_small {D x r P k : ℕ} (hD : 0 < D)
    (balance : 4096 * (x + 1) * (r + 1) * P = 6561 * x * r * D)
    (gap : 4096 * (k + 1) * P ≤ 6561 * k * D) :
    x ≤ 2 * k ∨ r ≤ 2 * k := by
  by_contra! h
  obtain ⟨hx, hr⟩ := h
  have hxpos : 0 < x := by omega
  have hrpos : 0 < r := by omega
  have hpos : 0 < 6561 * x * r * D := by positivity
  have hp : 0 < P := by
    by_contra! hz
    have hzero : P = 0 := by omega
    rw [hzero, mul_zero] at balance
    omega
  have hm : (4096 * P) * ((k + 1) * (x * r)) ≤
      (4096 * P) * (k * ((x + 1) * (r + 1))) := by
    calc
      _ = (4096 * (k + 1) * P) * (x * r) := by ring
      _ ≤ (6561 * k * D) * (x * r) := Nat.mul_le_mul_right _ gap
      _ = k * (6561 * x * r * D) := by ring
      _ = k * (4096 * (x + 1) * (r + 1) * P) := by rw [balance]
      _ = _ := by ring
  have reduced := Nat.le_of_mul_le_mul_left hm (show 0 < 4096 * P by positivity)
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 * k + 1 ≤ x by omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 2 * k + 1 ≤ r by omega)
  rw [hu, hv] at reduced
  nlinarith [Nat.zero_le (k * u), Nat.zero_le (k * v), Nat.zero_le (u * v)]

end OMA.ForestGap

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R2

/-- A uniform gap below 6561/4096 for forests with seven powers of 3 and no 37. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ T : Finset ℕ,
    (∀ q ∈ T, q.Prime ∧ 3 < q ∧ q ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ)) →
    37 ∉ T →
    (∃ b : ℕ, (∏ q ∈ T, (q + 1)) ∣ 2 ^ b * 3 ^ 7 * ∏ q ∈ T, q) →
    4096 * (∏ q ∈ T, (q + 1)) < 6561 * (∏ q ∈ T, q) →
    4096 * (k + 1) * (∏ q ∈ T, (q + 1)) ≤ 6561 * k * (∏ q ∈ T, q)

/-- After removing 37, 19 and 5, one external factor 37 remains and the budget is six. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ U : Finset ℕ,
    (∀ q ∈ U, q.Prime ∧ 3 < q ∧ q ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧
      q ∉ ({5, 19, 37} : Finset ℕ)) →
    (∃ b : ℕ, (∏ q ∈ U, (q + 1)) ∣ 2 ^ b * 3 ^ 6 * 37 * ∏ q ∈ U, q) →
    65536 * (∏ q ∈ U, (q + 1)) < 80919 * (∏ q ∈ U, q) →
    65536 * (k + 1) * (∏ q ∈ U, (q + 1)) ≤ 80919 * k * (∏ q ∈ U, q)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2.H1 := by
  rintro ⟨k₁, without37⟩ ⟨k₂, with37⟩
  refine ⟨max 12 (2 * max k₁ k₂), ?_⟩
  intro n perfect only exponent high rank
  let a := padicValNat 2 n
  change a ≤ _
  by_cases large : 12 ≤ a
  swap
  · omega
  obtain ⟨t, ht, ha⟩ := ForestNormalization.rank_zero (by omega : 0 < a) high rank
  obtain ⟨Q, hQ, balance⟩ := ForestNormalization.normalized perfect only exponent large
  have primes : ∀ q ∈ Q, Nat.Prime q := fun q hq => (hQ q hq).1
  obtain ⟨r, hr, h3, hseed, ar⟩ := OMA.ForestErase.exists_marked_prime ht ha primes balance
  let T := Q.erase r
  have ⟨budget, weight⟩ := OMA.ForestErase.erase_marked_prime large primes balance hr hseed h3
  have support : ∀ q ∈ T, q.Prime ∧ 3 < q ∧ q ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) :=
    fun q hq => hQ q (Finset.mem_of_mem_erase hq)
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos (fun q hq => (support q hq).1.pos)
  have below := OMA.ForestGap.strict_gap pos weight
  obtain ⟨k, gap, hk⟩ : ∃ k : ℕ,
      4096 * (k + 1) * (∏ q ∈ T, (q + 1)) ≤ 6561 * k * (∏ q ∈ T, q) ∧ k ≤ max k₁ k₂ := by
    by_cases h37 : 37 ∈ T
    · let U := T \ {5, 19, 37}
      obtain ⟨_, _, shifts, bases, smaller⟩ := UnitaryPerfect.Forest.strip37
        (fun q hq => (support q hq).1) budget h37
      have allowed : ∀ q ∈ U, q.Prime ∧ 3 < q ∧ q ∉ ({7, 17, 67, 83, 331, 661} : Finset ℕ) ∧
          q ∉ ({5, 19, 37} : Finset ℕ) := by
        intro q hq
        obtain ⟨mem, ex⟩ := Finset.mem_sdiff.mp hq
        obtain ⟨hp, hbig, hfree⟩ := support q mem
        exact ⟨hp, hbig, hfree, ex⟩
      change 4096 * (∏ q ∈ T, (q + 1)) < 6561 * (∏ q ∈ T, q) at below
      rw [shifts, bases] at below
      have narrow : 65536 * (∏ q ∈ U, (q + 1)) < 80919 * (∏ q ∈ U, q) := by
        dsimp only [U]; omega
      have adjusted := with37 U allowed smaller narrow
      refine ⟨k₂, ?_, le_max_right _ _⟩
      rw [shifts, bases]
      dsimp only [U] at adjusted
      nlinarith only [adjusted]
    · exact ⟨k₁, without37 T support h37 budget below, le_max_left _ _⟩
  have either := OMA.ForestGap.one_parameter_small pos weight gap
  have ax : a ≤ 2^a := (Nat.lt_two_pow_self (n := a)).le
  have hbound := either.elim (fun x => ax.trans x) (fun x => ar.trans x)
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R2_H1_R2
