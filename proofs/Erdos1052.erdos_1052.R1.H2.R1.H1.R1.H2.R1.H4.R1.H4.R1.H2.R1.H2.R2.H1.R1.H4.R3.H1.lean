import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R3
import Mathlib

/-!
Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R2.H1.R1.H4.R3.H1.

Here n is unitary perfect, 53 is its only repeated odd prime and a = v2(n) is 2 mod 4.
If d divides a / 2 (an odd number), then 2^(2d) + 1 divides 2^a + 1, the unitary block of the prime 2,
so every odd prime factor of 2^(2d) + 1 divides n. Every other odd prime p of n is simple, so its block is p + 1.
An odd prime r other than 53 can divide at most one block, and only once: otherwise r^2 divides 2n.
Since a is 2 mod 4, 5 divides 2^a + 1, so 5 is a simple prime of n and its block 6 holds the factor 3.

Each listed d is excluded in one of two ways.
* A known divisor r of 2^(2d) + 1 with r = 2 mod 3 and 5, 53 not dividing r: r has a prime factor s = 2 mod 3
  (exists_prime_mod3 of the merged reduction R1.H2.R1.H1.R1), so 3 divides the blocks of both s and 5.
  The divisors come from a search of q = 4em + 1 (e an odd divisor of d) and from the public factor tables
  of 2^m + 1 (factordb.com); the Lean file only checks that r divides 2^(2d) + 1.
* A chain: a prime of 2^(2d) + 1, then prime factors of p + 1 for simple p, until a prime r appears twice
  (in two blocks, as a square in one block, or in a block and in 2^(2d) + 1).
prod_eq_two_mul is the merged lemma of reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.lean.
-/

namespace OMA.P_E1052_z53

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_prime_mod3)

/-- Rules for the odd prime factors of n, for one class d with X = 2^(2d) + 1. -/
def Facts (P : ℕ → Prop) (X : ℕ) : Prop :=
  (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ X → P r) ∧
  (∀ q p : ℕ, P p → p ≠ 53 → q.Prime → q ≠ 2 → q ∣ p + 1 → P q) ∧
  (∀ p p' r : ℕ, P p → P p' → p ≠ p' → p ≠ 53 → p' ≠ 53 → r.Prime → r ≠ 2 → r ≠ 53 →
    r ∣ p + 1 → r ∣ p' + 1 → False) ∧
  (∀ p r : ℕ, P p → p ≠ 53 → r.Prime → r ≠ 2 → r ≠ 53 → r ^ 2 ∣ p + 1 → False) ∧
  (∀ p r : ℕ, P p → p ≠ 53 → r.Prime → r ≠ 2 → r ≠ 53 → r ∣ X → r ∣ p + 1 → False)

theorem facts_of {n d : ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (h53 : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (ha : padicValNat 2 n % 4 = 2) (hd : d ∣ padicValNat 2 n / 2) :
    Facts (fun p => p ∈ n.primeFactors ∧ p ≠ 2) (2 ^ (2 * d) + 1) := by
  have hn : n ≠ 0 := good.2.ne'
  have noSq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 53 → r ^ 2 ∣ 2 * n → False := by
    intro r pr r2 r53 h
    have hc : Nat.Coprime (r ^ 2) 2 :=
      Nat.Coprime.pow_left 2 ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    exact r53 ((h53 r).mp ⟨pr, r2, hc.dvd_of_dvd_mul_left h⟩)
  have blk : ∀ q c : ℕ, q ∈ n.primeFactors → c ∣ 1 + q ^ n.factorization q → c ∣ 2 * n := by
    intro q c mq dv
    rw [← prod_eq_two_mul good]
    exact dv.trans (Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) mq)
  have two : ∀ p p' r : ℕ, p ∈ n.primeFactors → p' ∈ n.primeFactors → p ≠ p' →
      r ∣ 1 + p ^ n.factorization p → r ∣ 1 + p' ^ n.factorization p' → r ^ 2 ∣ 2 * n := by
    intro p p' r m m' ne dv dv'
    have hsub : ({p, p'} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact m
      · exact m'
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => 1 + q ^ n.factorization q) hsub
    rw [Finset.prod_pair ne, prod_eq_two_mul good] at h
    rw [pow_two]
    exact (mul_dvd_mul dv dv').trans h
  have blkS : ∀ p : ℕ, p ∈ n.primeFactors → p ≠ 2 → p ≠ 53 →
      1 + p ^ n.factorization p = p + 1 := by
    intro p mp p2 p53
    have pp := Nat.prime_of_mem_primeFactors mp
    have ep : 1 ≤ n.factorization p :=
      pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mp)
    have es : n.factorization p = 1 := by
      by_contra h
      exact p53 ((h53 p).mp ⟨pp, p2, (pp.pow_dvd_iff_le_factorization hn).mpr (by omega)⟩)
    rw [es, pow_one, add_comm]
  have odd_of : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ 2 * n → c ∈ n.primeFactors := fun c pc c2 h =>
    Nat.mem_primeFactors.mpr ⟨pc, (pc.dvd_mul.mp h).resolve_left
      (fun h => c2 ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp h)), hn⟩
  have m2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0)).trans pow_padicValNat_dvd, hn⟩
  have lift : 2 ^ (2 * d) + 1 ∣ 1 + 2 ^ n.factorization 2 := by
    obtain ⟨k, hk⟩ := hd
    have hodd : Odd (padicValNat 2 n / 2) := Nat.odd_iff.mpr (by omega)
    have kodd : Odd k := by
      rw [hk] at hodd
      exact (Nat.odd_mul.mp hodd).2
    have ha2 : padicValNat 2 n = 2 * (d * k) := by
      rw [← hk]
      omega
    rw [← mul_assoc] at ha2
    rw [Nat.factorization_def n Nat.prime_two, ha2, pow_mul 2 (2 * d) k, add_comm 1]
    simpa only [one_pow] using kodd.nat_add_dvd_pow_add_pow (2 ^ (2 * d)) 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r pr r2 dv
    exact ⟨odd_of r pr r2 (blk 2 r m2 (dv.trans lift)), r2⟩
  · rintro q p ⟨mp, p2⟩ p53 pq q2 dv
    refine ⟨odd_of q pq q2 (blk p q mp ?_), q2⟩
    rw [blkS p mp p2 p53]
    exact dv
  · rintro p p' r ⟨mp, p2⟩ ⟨mp', p2'⟩ ne p53 p53' pr r2 r53 dv dv'
    refine noSq r pr r2 r53 (two p p' r mp mp' ne ?_ ?_)
    · rw [blkS p mp p2 p53]
      exact dv
    · rw [blkS p' mp' p2' p53']
      exact dv'
  · rintro p r ⟨mp, p2⟩ p53 pr r2 r53 dv
    refine noSq r pr r2 r53 (blk p (r ^ 2) mp ?_)
    rw [blkS p mp p2 p53]
    exact dv
  · rintro p r ⟨mp, p2⟩ p53 pr r2 r53 dX dv
    refine noSq r pr r2 r53 (two 2 p r m2 mp (Ne.symm p2) (dX.trans lift) ?_)
    rw [blkS p mp p2 p53]
    exact dv

/-- A divisor r = 2 mod 3 of X, prime to 2, 5 and 53, gives a simple prime s = 2 mod 3 next to 5. -/
theorem kill3 {P : ℕ → Prop} {X : ℕ} (hF : Facts P X) (h5 : P 5) (r : ℕ) (hr : r ∣ X)
    (r3 : r % 3 = 2) (r2 : r % 2 = 1) (r5 : r % 5 ≠ 0) (r53 : r % 53 ≠ 0) : False := by
  obtain ⟨s, sp, sd, s3⟩ := exists_prime_mod3 r r3
  have s2 : s ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd sd
    omega
  have s5 : s ≠ 5 := by
    rintro rfl
    exact r5 (Nat.mod_eq_zero_of_dvd sd)
  have s53 : s ≠ 53 := by
    rintro rfl
    exact r53 (Nat.mod_eq_zero_of_dvd sd)
  have hs := hF.1 s sp s2 (sd.trans hr)
  exact hF.2.2.1 s 5 3 hs h5 s5 s53 (by decide) Nat.prime_three (by decide) (by decide)
    (by omega) (by decide)

/-- Membership helpers for the explicit Finset of the target. -/
theorem all_insert {Q : ℕ → Prop} {a : ℕ} {s : Finset ℕ} (ha : Q a) (hs : ∀ x ∈ s, Q x) :
    ∀ x ∈ insert a s, Q x := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact ha
  · exact hs x h

theorem all_single {Q : ℕ → Prop} {a : ℕ} (ha : Q a) : ∀ x ∈ ({a} : Finset ℕ), Q x := by
  intro x hx
  rw [Finset.mem_singleton.mp hx]
  exact ha

theorem all_union {Q : ℕ → Prop} {s t : Finset ℕ} (hs : ∀ x ∈ s, Q x) (ht : ∀ x ∈ t, Q x) :
    ∀ x ∈ s ∪ t, Q x := by
  intro x hx
  rcases Finset.mem_union.mp hx with h | h
  · exact hs x h
  · exact ht x h

theorem pr_3 : Nat.Prime 3 := by norm_num

theorem pr_5 : Nat.Prime 5 := by norm_num

theorem pr_109 : Nat.Prime 109 := by norm_num

theorem pr_197 : Nat.Prime 197 := by norm_num

theorem pr_199 : Nat.Prime 199 := by norm_num

theorem pr_229 : Nat.Prime 229 := by norm_num

theorem pr_397 : Nat.Prime 397 := by norm_num

theorem pr_1069 : Nat.Prime 1069 := by norm_num

theorem pr_2897 : Nat.Prime 2897 := by norm_num

theorem pr_4549 : Nat.Prime 4549 := by norm_num

theorem pr_11587 : Nat.Prime 11587 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_23173 : Nat.Prime 23173 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_23633 : Nat.Prime 23633 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_58309 : Nat.Prime 58309 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_94531 : Nat.Prime 94531 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_189061 : Nat.Prime 189061 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_263191 : Nat.Prime 263191 := by norm_num

set_option maxRecDepth 100000 in
theorem pr_526381 : Nat.Prime 526381 := by norm_num

theorem cls_5 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 5) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 41 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_7 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 7) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 29 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_9 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 9) + 1)) : False := by
  have h109 := hF.1 109 pr_109 (by decide) (by decide +kernel)
  exact hF.2.2.2.2 109 5 h109 (by decide) pr_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem cls_11 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 11) + 1)) : False := by
  have h397 := hF.1 397 pr_397 (by decide) (by decide +kernel)
  have h199 := hF.2.1 199 397 h397 (by decide) pr_199 (by decide) (by decide +kernel)
  exact hF.2.2.2.1 199 5 h199 (by decide) pr_5 (by decide) (by decide) (by decide +kernel)

theorem cls_13 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 13) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1613 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_17 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 17) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 137 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_19 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 19) + 1)) : False := by
  have h229 := hF.1 229 pr_229 (by decide) (by decide +kernel)
  exact hF.2.2.2.2 229 5 h229 (by decide) pr_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem cls_23 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 23) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_29 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 29) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 107367629 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_31 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 31) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 8681 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_37 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 37) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 149 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_41 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 41) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 10169 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_43 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 43) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 173 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_47 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 47) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_53 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 53) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 586477649 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_59 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 59) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1181 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_61 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 61) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1709 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_67 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 67) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 269 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_71 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 71) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 569 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_73 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 73) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 293 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_79 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 79) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 317 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_83 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 83) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 46202197673 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_89 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 89) + 1)) : False := by
  have h1069 := hF.1 1069 pr_1069 (by decide) (by decide +kernel)
  exact hF.2.2.2.2 1069 5 h1069 (by decide) pr_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem cls_97 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 97) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 389 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_101 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 101) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 809 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_103 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 103) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 41201 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_107 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 107) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 857 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_109 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 109) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5669 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_113 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 113) + 1)) : False := by
  have h58309 := hF.1 58309 pr_58309 (by decide) (by decide +kernel)
  exact hF.2.2.2.2 58309 5 h58309 (by decide) pr_5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem cls_127 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 127) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 509 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_131 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 131) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 269665073 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_137 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 137) + 1)) : False := by
  have h189061 := hF.1 189061 pr_189061 (by decide) (by decide +kernel)
  have h94531 := hF.2.1 94531 189061 h189061 (by decide) pr_94531 (by decide) (by decide +kernel)
  have h23633 := hF.2.1 23633 94531 h94531 (by decide) pr_23633 (by decide) (by decide +kernel)
  exact hF.2.2.2.1 23633 3 h23633 (by decide) pr_3 (by decide) (by decide) (by decide +kernel)

theorem cls_139 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 139) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 557 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_149 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 149) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 12961064789 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_151 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 151) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 130530323901899210670077 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_157 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 157) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2203942033439148343973 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_163 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 163) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 653 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_167 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 167) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 27395325377910797 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_173 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 173) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 13625405957 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_179 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 179) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 31815461 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_181 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 181) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9413 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_191 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 191) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3821 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_193 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 193) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 773 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_197 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 197) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 51480369709170501304394118553664009 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_199 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 199) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 797 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_211 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 211) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 95110361 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_223 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 223) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 11597 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_227 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 227) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 83132849 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_229 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 229) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 33074236421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_233 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 233) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3108221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_239 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 239) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 77852679293 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_241 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 241) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 15594629 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_251 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 251) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5021 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_257 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 257) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 360197837 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_263 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 263) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 731141 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_269 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 269) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2153 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_271 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 271) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3477396520339709531699943780276325113101 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_277 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 277) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1109 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_281 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 281) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 91568909 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_293 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 293) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5861 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_307 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 307) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1229 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_311 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 311) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_313 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 313) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 42569 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_317 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 317) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 344759057 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_331 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 331) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 589181 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_337 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 337) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5393 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_347 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 347) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2777 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_349 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 349) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 763613 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_353 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 353) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 541028249071570661 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_359 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 359) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 195352923041 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_367 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 367) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 92525303484856757 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_373 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 373) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_379 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 379) + 1)) : False := by
  have h4549 := hF.1 4549 pr_4549 (by decide) (by decide +kernel)
  exact hF.2.2.2.1 4549 5 h4549 (by decide) pr_5 (by decide) (by decide) (by decide +kernel)

theorem cls_383 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 383) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 42937449997563729850241 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_389 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 389) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 17117 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_397 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 397) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 11117 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_401 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 401) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3209 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_409 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 409) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1637 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_419 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 419) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 53633 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_421 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 421) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 31142213 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_431 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 431) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 91373 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_433 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 433) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1733 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_439 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 439) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 44210591644829 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_449 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 449) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3593 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_457 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 457) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6196333979234679466021864314534473 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_461 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 461) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 14753 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_463 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 463) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 16694937341 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_467 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 467) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 13453337 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_479 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 479) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9148411421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_487 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 487) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1949 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_491 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 491) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3929 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_499 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 499) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1997 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_503 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 503) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 10061 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_509 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 509) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4073 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_521 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 521) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 16673 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_523 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 523) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 8369 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_541 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 541) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1281089 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_547 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 547) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 67887077 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_557 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 557) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 91441702997 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_563 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 563) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 51797 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_569 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 569) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 257189 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_571 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 571) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 94600997 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_577 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 577) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2309 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_587 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 587) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2434616217281 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_593 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 593) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 23360190343863455255753897 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_599 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 599) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4793 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_601 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 601) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 322191336498946329196503049475322564558677154558189688098324958943433876457693205092709 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_607 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 607) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6391568743817 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_613 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 613) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 17458241 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_617 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 617) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 86381 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_619 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 619) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2477 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_631 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 631) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 328121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_641 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 641) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 62248793 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_643 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 643) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5926025872693688636842717229 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_647 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 647) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9679121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_659 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 659) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5273 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_661 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 661) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 93405283373 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_673 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 673) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2693 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_677 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 677) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5417 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_683 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 683) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4247404264818657138999305956174050798533446150193040233 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_691 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 691) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 11057 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_701 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 701) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4846812462461 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_709 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 709) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2837 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_719 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 719) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 980996410232957 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_727 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 727) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2909 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_733 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 733) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 627449 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_739 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 739) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2957 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_743 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 743) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 260683037 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_751 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 751) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 195074519591093 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_757 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 757) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 83940354459118810481 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_761 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 761) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1567661 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_769 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 769) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1508116661 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_773 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 773) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 961613 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_787 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 787) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 14121929 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_797 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 797) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2097515909 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_809 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 809) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6473 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_811 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 811) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5336381 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_821 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 821) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 356378849959441965290887469317261822121 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_823 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 823) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 924509587369596772157 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_827 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 827) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 36389 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_829 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 829) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 12624459932825972330038421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_839 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 839) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5564249 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_849 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 849) + 1)) : False := by
  have h526381 := hF.1 526381 pr_526381 (by decide) (by decide +kernel)
  have h263191 := hF.2.1 263191 526381 h526381 (by decide) pr_263191 (by decide) (by decide +kernel)
  have h197 := hF.2.1 197 263191 h263191 (by decide) pr_197 (by decide) (by decide +kernel)
  exact hF.2.2.2.1 197 3 h197 (by decide) pr_3 (by decide) (by decide) (by decide +kernel)

theorem cls_853 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 853) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3413 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_857 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 857) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6871169125116761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_859 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 859) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 18970157 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_863 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 863) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 46619255366962328167412700221 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_877 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 877) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 8045864609 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_881 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 881) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 292493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_883 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 883) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3533 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_887 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 887) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 154247171201 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_907 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 907) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 267301538121080056247956934369 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_911 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 911) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 29153 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_919 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 919) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3677 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_929 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 929) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 7433 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_937 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 937) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 802073 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_941 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 941) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3383837 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_947 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 947) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 189401 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_953 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 953) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2809306768001 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_967 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 967) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 328781 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_971 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 971) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 19421 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_977 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 977) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 415313933724293297909 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_991 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 991) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 27749 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_997 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 997) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3989 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1009 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1009) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1291942943772106529500099325194662891337468227487983754043873 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1013 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1013) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 33449261 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1019 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1019) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 223030353552686687144432969 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1031 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1031) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 32993 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1033 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1033) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4133 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1039 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1039) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4157 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1049 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1049) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4640777 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1051 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1051) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 92489 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1061 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1061) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 49459577 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1063 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1063) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4253 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1069 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1069) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9900693519731369541341 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1087 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1087) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4349 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1091 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1091) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2070456161 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1093 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1093) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4373 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1097 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1097) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 114089 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1103 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1103) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 525029 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1109 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1109) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 115337 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1117 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1117) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 71514809 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1123 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1123) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1129 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1129) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4517 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1151 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1151) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 36833 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1153 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1153) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 109361035361 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1163 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1163) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 37217 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1171 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1171) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2384970647060589977 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1181 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1181) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1369961 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1187 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1187) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9497 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1193 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1193) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 55665356141 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1201 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1201) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 2786321 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1213 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1213) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 25893760589 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1217 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1217) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 101979207156581 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1223 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1223) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 68489 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1229 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1229) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9833 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1231 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1231) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 34469 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1237 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1237) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 601825241 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1249 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1249) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 529577 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1259 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1259) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 28277141 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1277 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1277) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 858916543349369 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1279 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1279) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4290691997 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1283 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1283) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 790966569629 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1289 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1289) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 10313 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1291 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1291) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5024694586458429351986046167371826130316951956646312584533 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1297 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1297) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5189 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1301 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1301) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 947129 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1303 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1303) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 67757 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1307 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1307) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 684869 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1319 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1319) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 28736963309 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1321 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1321) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 57179215517 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1327 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1327) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5309 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1361 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1361) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 157877 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1367 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1367) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 35427173 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1373 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1373) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 123906905264936191900371461 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1381 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1381) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 963517740819081137 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1399 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1399) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1163969 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1409 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1409) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 11273 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1423 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1423) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5693 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1427 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1427) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 713501 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1429 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1429) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5717 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1433 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1433) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 44461655778705001209464244077 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1439 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1439) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 564089 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1447 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1447) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4913817247313447742761 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1451 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1451) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 133493 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1453 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1453) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5813 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1459 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1459) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 30277164043193 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1471 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1471) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 23537 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1481 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1481) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 3424073 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1483 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1483) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 88843448429056637 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1487 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1487) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 11897 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1489 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1489) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 59561 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1493 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1493) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 47777 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1499 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1499) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 36123396542237915182866917 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1511 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1511) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 9424274631762648958808967056572535480431546338142987161335979733211918841293012382084001024020378494187858025100118117899898039853874812153896378034254214035708316419250325394335094739437257088320584038756162386187020687723724307982926488016825055884663263047807937462560029936048885656181750857964117241040866671298880352839166963823487830353901264101393787879658227593268150865417340236937898156766269275544957 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1543 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1543) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6173 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1549 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1549) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6197 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1567 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1567) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6269 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1571 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1571) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 691241 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1579 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1579) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6317 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1597 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1597) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6389 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1601 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1601) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 12809 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1607 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1607) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 668513 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1609 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1609) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 5702297 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1619 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1619) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 12953 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1627 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1627) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 45557 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1657 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1657) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 26513 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1663 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1663) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6653 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1697 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1697) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 13577 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1699 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1699) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 67961 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1709 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1709) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 143081085509489246955773181518770172477 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1721 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1721) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 96377 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1733 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1733) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 154645367950011334243414460732370584024119413852837011961074003950277292354520807421846765232030906011665966754515340670410660912399533535424346342119319458329320145960328406253879315318713451779820947579310705824228465959369447855979095193350118612265452902110913466470806571832667623224366656070510023211801252924151044779919476444836403113164742625599711318426446726866761727005151866149273570836962763534559466871373021446949544704808139361088157773517016689497253552139605819607737 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1747 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1747) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 27953 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1753 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1753) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 7013 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1777 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1777) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 7109 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1783 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1783) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1889981 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1787 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1787) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 264375929 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1789 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1789) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 49437032789 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1811 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1811) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 14489 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1823 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1823) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 58337 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1831 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1831) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 95213 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1847 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1847) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 125597 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1861 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1861) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1152455574353 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1867 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1867) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 4382669950152869 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1871 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1871) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1502718062508964750742788380740008792272513900926961080265393963047862962920160864992552187410634642159268960885477834671665680369888434492512891170489925820674101878337939746725200314632726420570943709684044617374275810103424991150000296297495571082871669451978346234173411587843159053647839832160176924389218562002820238941633040712770875541928964466255641716852072950625930557339926179211630429578339821114255238744456182837688437783773230355223349473736561795802475569024325609576437384521936609779813356280187253812222533657807661203797728265041720156089 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1873 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1873) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 877650341 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1879 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1879) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 7517 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1889 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1889) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 30979601 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1907 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1907) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 948679334770882116578007929 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1931 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1931) + 1)) : False := by
  have h23173 := hF.1 23173 pr_23173 (by decide) (by decide +kernel)
  have h11587 := hF.2.1 11587 23173 h23173 (by decide) pr_11587 (by decide) (by decide +kernel)
  have h2897 := hF.2.1 2897 11587 h11587 (by decide) pr_2897 (by decide) (by decide +kernel)
  exact hF.2.2.2.1 2897 3 h2897 (by decide) pr_3 (by decide) (by decide) (by decide +kernel)

theorem cls_1933 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1933) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 12195249347332865857250224356329 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1951 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1951) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 54629 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1959 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1959) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 116673471615955250495594573135811240886324188129761242915544029656699856458302557265416070842833803773721563973361830433807413 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1973 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1973) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 6314120873 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1987 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1987) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 7949 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem cls_1993 (P : ℕ → Prop) (hF : Facts P (2 ^ (2 * 1993) + 1)) : False := by
  exact kill3 hF (hF.1 5 pr_5 (by decide) (by decide +kernel)) 1299437 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end OMA.P_E1052_z53

open OMA.P_E1052_z53 in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H4_R3.H1 := by
  intro n good h53 ha
  have q : ∀ d : ℕ, (Facts (fun p => p ∈ n.primeFactors ∧ p ≠ 2) (2 ^ (2 * d) + 1) → False) →
      ¬ d ∣ padicValNat 2 n / 2 :=
    fun d k bad => k (facts_of good h53 ha bad)
  have g0 : ∀ x ∈ ({5, 7, 9, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 5 (cls_5 _))
      (all_insert (q 7 (cls_7 _))
      (all_insert (q 9 (cls_9 _))
      (all_insert (q 11 (cls_11 _))
      (all_insert (q 13 (cls_13 _))
      (all_insert (q 17 (cls_17 _))
      (all_insert (q 19 (cls_19 _))
      (all_insert (q 23 (cls_23 _))
      (all_insert (q 29 (cls_29 _))
      (all_insert (q 31 (cls_31 _))
      (all_insert (q 37 (cls_37 _))
      (all_insert (q 41 (cls_41 _))
      (all_insert (q 43 (cls_43 _))
      (all_insert (q 47 (cls_47 _))
      (all_insert (q 53 (cls_53 _))
      (all_insert (q 59 (cls_59 _))
      (all_insert (q 61 (cls_61 _))
      (all_insert (q 67 (cls_67 _))
      (all_insert (q 71 (cls_71 _))
      (all_insert (q 73 (cls_73 _))
      (all_insert (q 79 (cls_79 _))
      (all_insert (q 83 (cls_83 _))
      (all_insert (q 89 (cls_89 _))
      (all_insert (q 97 (cls_97 _))
      (all_insert (q 101 (cls_101 _))
      (all_insert (q 103 (cls_103 _))
      (all_insert (q 107 (cls_107 _))
      (all_insert (q 109 (cls_109 _))
      (all_insert (q 113 (cls_113 _))
      (all_insert (q 127 (cls_127 _))
      (all_insert (q 131 (cls_131 _))
      (all_insert (q 137 (cls_137 _))
      (all_insert (q 139 (cls_139 _))
      (all_insert (q 149 (cls_149 _))
      (all_insert (q 151 (cls_151 _))
      (all_insert (q 157 (cls_157 _))
      (all_insert (q 163 (cls_163 _))
      (all_insert (q 167 (cls_167 _))
      (all_insert (q 173 (cls_173 _))
      (all_single (q 179 (cls_179 _)))))))))))))))))))))))))))))))))))))))))
  have g1 : ∀ x ∈ ({181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 181 (cls_181 _))
      (all_insert (q 191 (cls_191 _))
      (all_insert (q 193 (cls_193 _))
      (all_insert (q 197 (cls_197 _))
      (all_insert (q 199 (cls_199 _))
      (all_insert (q 211 (cls_211 _))
      (all_insert (q 223 (cls_223 _))
      (all_insert (q 227 (cls_227 _))
      (all_insert (q 229 (cls_229 _))
      (all_insert (q 233 (cls_233 _))
      (all_insert (q 239 (cls_239 _))
      (all_insert (q 241 (cls_241 _))
      (all_insert (q 251 (cls_251 _))
      (all_insert (q 257 (cls_257 _))
      (all_insert (q 263 (cls_263 _))
      (all_insert (q 269 (cls_269 _))
      (all_insert (q 271 (cls_271 _))
      (all_insert (q 277 (cls_277 _))
      (all_insert (q 281 (cls_281 _))
      (all_insert (q 293 (cls_293 _))
      (all_insert (q 307 (cls_307 _))
      (all_insert (q 311 (cls_311 _))
      (all_insert (q 313 (cls_313 _))
      (all_insert (q 317 (cls_317 _))
      (all_insert (q 331 (cls_331 _))
      (all_insert (q 337 (cls_337 _))
      (all_insert (q 347 (cls_347 _))
      (all_insert (q 349 (cls_349 _))
      (all_insert (q 353 (cls_353 _))
      (all_insert (q 359 (cls_359 _))
      (all_insert (q 367 (cls_367 _))
      (all_insert (q 373 (cls_373 _))
      (all_insert (q 379 (cls_379 _))
      (all_insert (q 383 (cls_383 _))
      (all_insert (q 389 (cls_389 _))
      (all_insert (q 397 (cls_397 _))
      (all_insert (q 401 (cls_401 _))
      (all_insert (q 409 (cls_409 _))
      (all_insert (q 419 (cls_419 _))
      (all_single (q 421 (cls_421 _)))))))))))))))))))))))))))))))))))))))))
  have g2 : ∀ x ∈ ({431, 433, 439, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 659, 661, 673, 677, 683} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 431 (cls_431 _))
      (all_insert (q 433 (cls_433 _))
      (all_insert (q 439 (cls_439 _))
      (all_insert (q 449 (cls_449 _))
      (all_insert (q 457 (cls_457 _))
      (all_insert (q 461 (cls_461 _))
      (all_insert (q 463 (cls_463 _))
      (all_insert (q 467 (cls_467 _))
      (all_insert (q 479 (cls_479 _))
      (all_insert (q 487 (cls_487 _))
      (all_insert (q 491 (cls_491 _))
      (all_insert (q 499 (cls_499 _))
      (all_insert (q 503 (cls_503 _))
      (all_insert (q 509 (cls_509 _))
      (all_insert (q 521 (cls_521 _))
      (all_insert (q 523 (cls_523 _))
      (all_insert (q 541 (cls_541 _))
      (all_insert (q 547 (cls_547 _))
      (all_insert (q 557 (cls_557 _))
      (all_insert (q 563 (cls_563 _))
      (all_insert (q 569 (cls_569 _))
      (all_insert (q 571 (cls_571 _))
      (all_insert (q 577 (cls_577 _))
      (all_insert (q 587 (cls_587 _))
      (all_insert (q 593 (cls_593 _))
      (all_insert (q 599 (cls_599 _))
      (all_insert (q 601 (cls_601 _))
      (all_insert (q 607 (cls_607 _))
      (all_insert (q 613 (cls_613 _))
      (all_insert (q 617 (cls_617 _))
      (all_insert (q 619 (cls_619 _))
      (all_insert (q 631 (cls_631 _))
      (all_insert (q 641 (cls_641 _))
      (all_insert (q 643 (cls_643 _))
      (all_insert (q 647 (cls_647 _))
      (all_insert (q 659 (cls_659 _))
      (all_insert (q 661 (cls_661 _))
      (all_insert (q 673 (cls_673 _))
      (all_insert (q 677 (cls_677 _))
      (all_single (q 683 (cls_683 _)))))))))))))))))))))))))))))))))))))))))
  have g3 : ∀ x ∈ ({691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 849, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 691 (cls_691 _))
      (all_insert (q 701 (cls_701 _))
      (all_insert (q 709 (cls_709 _))
      (all_insert (q 719 (cls_719 _))
      (all_insert (q 727 (cls_727 _))
      (all_insert (q 733 (cls_733 _))
      (all_insert (q 739 (cls_739 _))
      (all_insert (q 743 (cls_743 _))
      (all_insert (q 751 (cls_751 _))
      (all_insert (q 757 (cls_757 _))
      (all_insert (q 761 (cls_761 _))
      (all_insert (q 769 (cls_769 _))
      (all_insert (q 773 (cls_773 _))
      (all_insert (q 787 (cls_787 _))
      (all_insert (q 797 (cls_797 _))
      (all_insert (q 809 (cls_809 _))
      (all_insert (q 811 (cls_811 _))
      (all_insert (q 821 (cls_821 _))
      (all_insert (q 823 (cls_823 _))
      (all_insert (q 827 (cls_827 _))
      (all_insert (q 829 (cls_829 _))
      (all_insert (q 839 (cls_839 _))
      (all_insert (q 849 (cls_849 _))
      (all_insert (q 853 (cls_853 _))
      (all_insert (q 857 (cls_857 _))
      (all_insert (q 859 (cls_859 _))
      (all_insert (q 863 (cls_863 _))
      (all_insert (q 877 (cls_877 _))
      (all_insert (q 881 (cls_881 _))
      (all_insert (q 883 (cls_883 _))
      (all_insert (q 887 (cls_887 _))
      (all_insert (q 907 (cls_907 _))
      (all_insert (q 911 (cls_911 _))
      (all_insert (q 919 (cls_919 _))
      (all_insert (q 929 (cls_929 _))
      (all_insert (q 937 (cls_937 _))
      (all_insert (q 941 (cls_941 _))
      (all_insert (q 947 (cls_947 _))
      (all_insert (q 953 (cls_953 _))
      (all_single (q 967 (cls_967 _)))))))))))))))))))))))))))))))))))))))))
  have g4 : ∀ x ∈ ({971, 977, 991, 997, 1009, 1013, 1019, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 971 (cls_971 _))
      (all_insert (q 977 (cls_977 _))
      (all_insert (q 991 (cls_991 _))
      (all_insert (q 997 (cls_997 _))
      (all_insert (q 1009 (cls_1009 _))
      (all_insert (q 1013 (cls_1013 _))
      (all_insert (q 1019 (cls_1019 _))
      (all_insert (q 1031 (cls_1031 _))
      (all_insert (q 1033 (cls_1033 _))
      (all_insert (q 1039 (cls_1039 _))
      (all_insert (q 1049 (cls_1049 _))
      (all_insert (q 1051 (cls_1051 _))
      (all_insert (q 1061 (cls_1061 _))
      (all_insert (q 1063 (cls_1063 _))
      (all_insert (q 1069 (cls_1069 _))
      (all_insert (q 1087 (cls_1087 _))
      (all_insert (q 1091 (cls_1091 _))
      (all_insert (q 1093 (cls_1093 _))
      (all_insert (q 1097 (cls_1097 _))
      (all_insert (q 1103 (cls_1103 _))
      (all_insert (q 1109 (cls_1109 _))
      (all_insert (q 1117 (cls_1117 _))
      (all_insert (q 1123 (cls_1123 _))
      (all_insert (q 1129 (cls_1129 _))
      (all_insert (q 1151 (cls_1151 _))
      (all_insert (q 1153 (cls_1153 _))
      (all_insert (q 1163 (cls_1163 _))
      (all_insert (q 1171 (cls_1171 _))
      (all_insert (q 1181 (cls_1181 _))
      (all_insert (q 1187 (cls_1187 _))
      (all_insert (q 1193 (cls_1193 _))
      (all_insert (q 1201 (cls_1201 _))
      (all_insert (q 1213 (cls_1213 _))
      (all_insert (q 1217 (cls_1217 _))
      (all_insert (q 1223 (cls_1223 _))
      (all_insert (q 1229 (cls_1229 _))
      (all_insert (q 1231 (cls_1231 _))
      (all_insert (q 1237 (cls_1237 _))
      (all_insert (q 1249 (cls_1249 _))
      (all_single (q 1259 (cls_1259 _)))))))))))))))))))))))))))))))))))))))))
  have g5 : ∀ x ∈ ({1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1543, 1549, 1567, 1571, 1579} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 1277 (cls_1277 _))
      (all_insert (q 1279 (cls_1279 _))
      (all_insert (q 1283 (cls_1283 _))
      (all_insert (q 1289 (cls_1289 _))
      (all_insert (q 1291 (cls_1291 _))
      (all_insert (q 1297 (cls_1297 _))
      (all_insert (q 1301 (cls_1301 _))
      (all_insert (q 1303 (cls_1303 _))
      (all_insert (q 1307 (cls_1307 _))
      (all_insert (q 1319 (cls_1319 _))
      (all_insert (q 1321 (cls_1321 _))
      (all_insert (q 1327 (cls_1327 _))
      (all_insert (q 1361 (cls_1361 _))
      (all_insert (q 1367 (cls_1367 _))
      (all_insert (q 1373 (cls_1373 _))
      (all_insert (q 1381 (cls_1381 _))
      (all_insert (q 1399 (cls_1399 _))
      (all_insert (q 1409 (cls_1409 _))
      (all_insert (q 1423 (cls_1423 _))
      (all_insert (q 1427 (cls_1427 _))
      (all_insert (q 1429 (cls_1429 _))
      (all_insert (q 1433 (cls_1433 _))
      (all_insert (q 1439 (cls_1439 _))
      (all_insert (q 1447 (cls_1447 _))
      (all_insert (q 1451 (cls_1451 _))
      (all_insert (q 1453 (cls_1453 _))
      (all_insert (q 1459 (cls_1459 _))
      (all_insert (q 1471 (cls_1471 _))
      (all_insert (q 1481 (cls_1481 _))
      (all_insert (q 1483 (cls_1483 _))
      (all_insert (q 1487 (cls_1487 _))
      (all_insert (q 1489 (cls_1489 _))
      (all_insert (q 1493 (cls_1493 _))
      (all_insert (q 1499 (cls_1499 _))
      (all_insert (q 1511 (cls_1511 _))
      (all_insert (q 1543 (cls_1543 _))
      (all_insert (q 1549 (cls_1549 _))
      (all_insert (q 1567 (cls_1567 _))
      (all_insert (q 1571 (cls_1571 _))
      (all_single (q 1579 (cls_1579 _)))))))))))))))))))))))))))))))))))))))))
  have g6 : ∀ x ∈ ({1597, 1601, 1607, 1609, 1619, 1627, 1657, 1663, 1697, 1699, 1709, 1721, 1733, 1747, 1753, 1777, 1783, 1787, 1789, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1879, 1889, 1907, 1931, 1933, 1951, 1959, 1973, 1987, 1993} : Finset ℕ), ¬ x ∣ padicValNat 2 n / 2 :=
    all_insert (q 1597 (cls_1597 _))
      (all_insert (q 1601 (cls_1601 _))
      (all_insert (q 1607 (cls_1607 _))
      (all_insert (q 1609 (cls_1609 _))
      (all_insert (q 1619 (cls_1619 _))
      (all_insert (q 1627 (cls_1627 _))
      (all_insert (q 1657 (cls_1657 _))
      (all_insert (q 1663 (cls_1663 _))
      (all_insert (q 1697 (cls_1697 _))
      (all_insert (q 1699 (cls_1699 _))
      (all_insert (q 1709 (cls_1709 _))
      (all_insert (q 1721 (cls_1721 _))
      (all_insert (q 1733 (cls_1733 _))
      (all_insert (q 1747 (cls_1747 _))
      (all_insert (q 1753 (cls_1753 _))
      (all_insert (q 1777 (cls_1777 _))
      (all_insert (q 1783 (cls_1783 _))
      (all_insert (q 1787 (cls_1787 _))
      (all_insert (q 1789 (cls_1789 _))
      (all_insert (q 1811 (cls_1811 _))
      (all_insert (q 1823 (cls_1823 _))
      (all_insert (q 1831 (cls_1831 _))
      (all_insert (q 1847 (cls_1847 _))
      (all_insert (q 1861 (cls_1861 _))
      (all_insert (q 1867 (cls_1867 _))
      (all_insert (q 1871 (cls_1871 _))
      (all_insert (q 1873 (cls_1873 _))
      (all_insert (q 1879 (cls_1879 _))
      (all_insert (q 1889 (cls_1889 _))
      (all_insert (q 1907 (cls_1907 _))
      (all_insert (q 1931 (cls_1931 _))
      (all_insert (q 1933 (cls_1933 _))
      (all_insert (q 1951 (cls_1951 _))
      (all_insert (q 1959 (cls_1959 _))
      (all_insert (q 1973 (cls_1973 _))
      (all_insert (q 1987 (cls_1987 _))
      (all_single (q 1993 (cls_1993 _))))))))))))))))))))))))))))))))))))))
  exact all_union g0 (all_union g1 (all_union g2 (all_union g3 (all_union g4 (all_union g5 (g6))))))
