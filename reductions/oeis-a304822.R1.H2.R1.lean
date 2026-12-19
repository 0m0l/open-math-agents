import OMAReductions.R_oeis_a304822_R1

/-!
An exact prime-power test for the unspaced product in @ordinarybob's A304822
reduction (PR #132007). Choose the largest prime factor of the index as the
spare. Every smaller prime power is covered by the next threshold.

Bertrand's postulate handles p = 2. At odd primes the square test asks for
one companion, and higher powers count the full valuation of each earlier
companion. Explicit witnesses for the 167 odd primes at most 1000 are
checked below. Argument and formalization by @follperson with OpenAI Codex.
-/

namespace PrimeCover

/-- Testing a prime power is necessary even when its spare factor is allowed to vary. -/
theorem power_of_cover {A p a : ℕ} (hA : 0 < A) (hp : p.Prime)
    (cover : ∃ s : ℕ, (s = 1 ∨ s.Prime) ∧ p^(a+1) ∣ s*A) : p^a ∣ A := by
  obtain ⟨s,hs,hd⟩ := cover
  rcases hs with rfl | hs
  · exact (pow_dvd_pow p (Nat.le_succ a)).trans (by simpa using hd)
  · have bound := (hp.pow_dvd_iff_le_factorization (mul_pos hs.pos hA).ne').1 hd
    rw [Nat.factorization_mul hs.ne_zero hA.ne', Finsupp.add_apply] at bound
    have one : s.factorization p ≤ 1 := by
      by_cases he : s = p
      · subst s; simp [hp.factorization_self]
      · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => he ((Nat.prime_dvd_prime_iff_eq hp hs).mp h).symm)]
        omega
    exact (hp.pow_dvd_iff_le_factorization hA.ne').2 (by omega)

section Companions
open Finset
variable {companion accumulated : ℕ → ℕ}
  (weight : ∀ j, companion j = if (j+1).Prime ∧ 5 ≤ j+1 then j+1+1 else 1)
  (product : ∀ n, accumulated n = 2 * ∏ j ∈ range (n-1), companion j)

include weight product in
theorem accum_positive (n : ℕ) : 0 < accumulated n := by
  rw [product]
  apply Nat.mul_pos (by decide)
  apply Finset.prod_pos
  intro i _
  rw [weight]; split <;> omega

include product in
theorem accum_mono {m n : ℕ} (hmn : m ≤ n) : accumulated m ∣ accumulated n := by
  rw [product m,product n]
  exact Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.range_mono (by omega)))

include weight product in
theorem one_factor {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ accumulated n ↔ ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < n ∧ p ∣ q+1 := by
  rw [product,hp.dvd_mul,or_iff_right (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hodd),
    hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j,hj,hd⟩
    have hj' := Finset.mem_range.mp hj
    rw [weight] at hd
    split at hd
    · rename_i h
      exact ⟨j+1,h.1,h.2,by omega,hd⟩
    · exact (hp.not_dvd_one hd).elim
  · rintro ⟨q,hq,h5,hn,hd⟩
    refine ⟨q-1,Finset.mem_range.mpr (by omega),?_⟩
    simpa [weight, show q-1+1=q by omega,hq,h5] using hd

include weight product in
theorem weighted_count {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (n : ℕ) :
    (accumulated n).factorization p = ∑ j ∈ range (n-1),
      if (j+1).Prime ∧ 5 ≤ j+1 then (j+1+1).factorization p else 0 := by
  have nz (j : ℕ) : companion j ≠ 0 := by rw [weight]; split <;> omega
  rw [product,Nat.factorization_mul (by decide) (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hodd),
    zero_add,Nat.factorization_prod_apply (fun j _ => nz j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [weight]
  split <;> simp

end Companions
end PrimeCover

namespace PrimeCover

theorem cover_of_prime_powers (A : ℕ → ℕ) (pos : ∀ n, 0 < A n)
    (mono : ∀ {i j : ℕ}, i ≤ j → A i ∣ A j)
    (tests : ∀ (p a : ℕ), p.Prime → 0 < a → p^a ∣ A (p^(a+1)))
    (n : ℕ) (hn : 0 < n) :
    ∃ s : ℕ, (s=1 ∨ s.Prime) ∧ n ∣ s*A n := by
  classical
  by_cases hn1 : n = 1
  · exact ⟨1, Or.inl rfl, by simp [hn1]⟩
  have hs : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  let p := n.primeFactors.max' hs
  have hpm : p ∈ n.primeFactors := Finset.max'_mem _ _
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hpn := Nat.dvd_of_mem_primeFactors hpm
  refine ⟨p, Or.inr hp, ?_⟩
  apply (Nat.factorization_prime_le_iff_dvd hn.ne' (mul_ne_zero hp.ne_zero (pos n).ne')).mp
  intro q hq
  rw [Nat.factorization_mul hp.ne_zero (pos n).ne', Finsupp.add_apply]
  by_cases hqn : q ∣ n
  · have hval := hq.factorization_pos_of_dvd hn.ne' hqn
    have hpow : q^(n.factorization q) ∣ n :=
      (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
    by_cases hqp : q = p
    · subst q
      have hrest : n.factorization p - 1 ≤ (A n).factorization p := by
        by_cases he : 0 < n.factorization p - 1
        · have ht := (tests p (n.factorization p - 1) hp he).trans
            (mono (show p^(n.factorization p - 1 + 1) ≤ n by
              rw [Nat.sub_add_cancel hval]
              exact Nat.le_of_dvd hn hpow))
          exact (hp.pow_dvd_iff_le_factorization (pos n).ne').mp ht
        · omega
      rw [hp.factorization_self]
      omega
    · have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
      have hqp_le : q ≤ p := Finset.le_max' _ q hqm
      have hcop : (q^(n.factorization q)).Coprime p :=
        ((Nat.coprime_primes hq hp).mpr hqp).pow_left _
      have hprod := hcop.mul_dvd_of_dvd_of_dvd hpow hpn
      have hbound : q^(n.factorization q + 1) ≤ n := by
        rw [pow_succ]
        exact (Nat.mul_le_mul_left _ hqp_le).trans (Nat.le_of_dvd hn hprod)
      have ht := (tests q (n.factorization q) hq hval).trans (mono hbound)
      have hv := (hq.pow_dvd_iff_le_factorization (pos n).ne').mp ht
      omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hqn]
    omega
end PrimeCover

namespace ProgressiveProductParam
open Finset

variable {companion accumulated : ℕ → ℕ}
    (weight : ∀ j, companion j = if (j+1).Prime ∧ 5 ≤ j+1 then j+1+1 else 1)
    (product : ∀ n, accumulated n = 2 * ∏ j ∈ range (n-1), companion j)

include weight product

lemma growth {m n p : ℕ} (hmp : m ≤ p) (hpn : p < n)
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    2 * accumulated m ∣ accumulated n := by
  have he : 2 ∣ companion (p-1) := by
    rw [weight, Nat.sub_add_cancel (by omega : 1 ≤ p), if_pos ⟨hp,hp5⟩]
    obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k+1, by omega⟩
  have hd := prod_dvd_prod_of_subset _ _ companion (by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (by have := mem_range.mp hj; omega)
    : insert (p-1) (range (m-1)) ⊆ range (n-1))
  rw [prod_insert (by simp only [mem_range]; omega)] at hd
  have hh := (mul_dvd_mul he (dvd_refl (∏ j ∈ range (m-1), companion j))).trans hd
  simpa only [product, mul_assoc] using Nat.mul_dvd_mul_left 2 hh

lemma two_pow_dvd_cutoff (a : ℕ) : 2^a ∣ accumulated (2^(a+1)) := by
  induction a with
  | zero => exact one_dvd _
  | succ a ih =>
    by_cases ha : a=0
    · subst a
      norm_num [product, weight]
    have hm : 4 ≤ 2^(a+1) := by
      have : 2 ≤ a+1 := by omega
      exact (by norm_num : 4 = 2^2) ▸ Nat.pow_le_pow_right (by omega) this
    obtain ⟨p,hp,hlo,hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(a+1)) (by positivity)
    have hlast : p < 2^(a+1+1) := by
      have hne : p ≠ 2^(a+1+1) := by
        intro heq
        have hdiv : 2 ∣ p := by rw [heq, pow_succ]; exact ⟨2^(a+1), by ring⟩
        have := (Nat.dvd_prime hp).mp hdiv
        omega
      rw [pow_succ] at hhi ⊢
      omega
    have hg := growth weight product hlo.le hlast hp (by omega)
    simpa only [pow_succ, Nat.mul_comm] using (mul_dvd_mul_left 2 ih).trans hg

end ProgressiveProductParam

namespace PrimeCompanionsSmall

set_option maxHeartbeats 4000000 in
private theorem block0 (p : ℕ) (hp : p.Prime) (hne : p ≠ 2)
    (lo : 0 ≤ p) (hi : p < 256) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p <;> norm_num at hp
  · exact (hne rfl).elim
  · exact ⟨5, by norm_num⟩
  · exact ⟨19, by norm_num⟩
  · exact ⟨13, by norm_num⟩
  · exact ⟨43, by norm_num⟩
  · exact ⟨103, by norm_num⟩
  · exact ⟨67, by norm_num⟩
  · exact ⟨37, by norm_num⟩
  · exact ⟨137, by norm_num⟩
  · exact ⟨173, by norm_num⟩
  · exact ⟨61, by norm_num⟩
  · exact ⟨73, by norm_num⟩
  · exact ⟨163, by norm_num⟩
  · exact ⟨257, by norm_num⟩
  · exact ⟨281, by norm_num⟩
  · exact ⟨211, by norm_num⟩
  · exact ⟨353, by norm_num⟩
  · exact ⟨487, by norm_num⟩
  · exact ⟨401, by norm_num⟩
  · exact ⟨283, by norm_num⟩
  · exact ⟨1021, by norm_num⟩
  · exact ⟨157, by norm_num⟩
  · exact ⟨331, by norm_num⟩
  · exact ⟨1423, by norm_num⟩
  · exact ⟨193, by norm_num⟩
  · exact ⟨1009, by norm_num⟩
  · exact ⟨617, by norm_num⟩
  · exact ⟨641, by norm_num⟩
  · exact ⟨653, by norm_num⟩
  · exact ⟨677, by norm_num⟩
  · exact ⟨761, by norm_num⟩
  · exact ⟨523, by norm_num⟩
  · exact ⟨547, by norm_num⟩
  · exact ⟨277, by norm_num⟩
  · exact ⟨1489, by norm_num⟩
  · exact ⟨1811, by norm_num⟩
  · exact ⟨313, by norm_num⟩
  · exact ⟨977, by norm_num⟩
  · exact ⟨1669, by norm_num⟩
  · exact ⟨691, by norm_num⟩
  · exact ⟨1789, by norm_num⟩
  · exact ⟨1447, by norm_num⟩
  · exact ⟨4201, by norm_num⟩
  · exact ⟨1543, by norm_num⟩
  · exact ⟨787, by norm_num⟩
  · exact ⟨397, by norm_num⟩
  · exact ⟨421, by norm_num⟩
  · exact ⟨1783, by norm_num⟩
  · exact ⟨907, by norm_num⟩
  · exact ⟨457, by norm_num⟩
  · exact ⟨3727, by norm_num⟩
  · exact ⟨1433, by norm_num⟩
  · exact ⟨3373, by norm_num⟩
  · exact ⟨3011, by norm_num⟩

set_option maxHeartbeats 4000000 in
private theorem block1 (p : ℕ) (hp : p.Prime)
    (lo : 256 ≤ p) (hi : p < 512) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p <;> norm_num at hp
  · exact ⟨3083, by norm_num⟩
  · exact ⟨1051, by norm_num⟩
  · exact ⟨1613, by norm_num⟩
  · exact ⟨541, by norm_num⟩
  · exact ⟨3323, by norm_num⟩
  · exact ⟨1123, by norm_num⟩
  · exact ⟨1697, by norm_num⟩
  · exact ⟨1171, by norm_num⟩
  · exact ⟨613, by norm_num⟩
  · exact ⟨3109, by norm_num⟩
  · exact ⟨1877, by norm_num⟩
  · exact ⟨1901, by norm_num⟩
  · exact ⟨661, by norm_num⟩
  · exact ⟨673, by norm_num⟩
  · exact ⟨2081, by norm_num⟩
  · exact ⟨2791, by norm_num⟩
  · exact ⟨3529, by norm_num⟩
  · exact ⟨2153, by norm_num⟩
  · exact ⟨733, by norm_num⟩
  · exact ⟨2237, by norm_num⟩
  · exact ⟨757, by norm_num⟩
  · exact ⟨1531, by norm_num⟩
  · exact ⟨2333, by norm_num⟩
  · exact ⟨2381, by norm_num⟩
  · exact ⟨8821, by norm_num⟩
  · exact ⟨3271, by norm_num⟩
  · exact ⟨6703, by norm_num⟩
  · exact ⟨5051, by norm_num⟩
  · exact ⟨1723, by norm_num⟩
  · exact ⟨3463, by norm_num⟩
  · exact ⟨877, by norm_num⟩
  · exact ⟨2657, by norm_num⟩
  · exact ⟨2693, by norm_num⟩
  · exact ⟨2741, by norm_num⟩
  · exact ⟨5531, by norm_num⟩
  · exact ⟨2777, by norm_num⟩
  · exact ⟨1867, by norm_num⟩
  · exact ⟨4789, by norm_num⟩
  · exact ⟨5843, by norm_num⟩
  · exact ⟨4909, by norm_num⟩
  · exact ⟨997, by norm_num⟩
  · exact ⟨2011, by norm_num⟩
  · exact ⟨9161, by norm_num⟩

set_option maxHeartbeats 4000000 in
private theorem block2 (p : ℕ) (hp : p.Prime)
    (lo : 512 ≤ p) (hi : p < 768) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p <;> norm_num at hp
  · exact ⟨2083, by norm_num⟩
  · exact ⟨3137, by norm_num⟩
  · exact ⟨4327, by norm_num⟩
  · exact ⟨1093, by norm_num⟩
  · exact ⟨5569, by norm_num⟩
  · exact ⟨2251, by norm_num⟩
  · exact ⟨3413, by norm_num⟩
  · exact ⟨4567, by norm_num⟩
  · exact ⟨1153, by norm_num⟩
  · exact ⟨2347, by norm_num⟩
  · exact ⟨2371, by norm_num⟩
  · exact ⟨3593, by norm_num⟩
  · exact ⟨1201, by norm_num⟩
  · exact ⟨1213, by norm_num⟩
  · exact ⟨3677, by norm_num⟩
  · exact ⟨2467, by norm_num⟩
  · exact ⟨1237, by norm_num⟩
  · exact ⟨12619, by norm_num⟩
  · exact ⟨7691, by norm_num⟩
  · exact ⟨9001, by norm_num⟩
  · exact ⟨3881, by norm_num⟩
  · exact ⟨3917, by norm_num⟩
  · exact ⟨7907, by norm_num⟩
  · exact ⟨1321, by norm_num⟩
  · exact ⟨9421, by norm_num⟩
  · exact ⟨2707, by norm_num⟩
  · exact ⟨2731, by norm_num⟩
  · exact ⟨1381, by norm_num⟩
  · exact ⟨2803, by norm_num⟩
  · exact ⟨4253, by norm_num⟩
  · exact ⟨8627, by norm_num⟩
  · exact ⟨1453, by norm_num⟩
  · exact ⟨4397, by norm_num⟩
  · exact ⟨8867, by norm_num⟩
  · exact ⟨2971, by norm_num⟩
  · exact ⟨6007, by norm_num⟩
  · exact ⟨10597, by norm_num⟩
  · exact ⟨13697, by norm_num⟩

set_option maxHeartbeats 4000000 in
private theorem block3 (p : ℕ) (hp : p.Prime)
    (lo : 768 ≤ p) (hi : p < 1001) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  interval_cases p <;> norm_num at hp
  · exact ⟨6151, by norm_num⟩
  · exact ⟨4637, by norm_num⟩
  · exact ⟨4721, by norm_num⟩
  · exact ⟨3187, by norm_num⟩
  · exact ⟨8089, by norm_num⟩
  · exact ⟨1621, by norm_num⟩
  · exact ⟨8209, by norm_num⟩
  · exact ⟨4937, by norm_num⟩
  · exact ⟨3307, by norm_num⟩
  · exact ⟨1657, by norm_num⟩
  · exact ⟨8389, by norm_num⟩
  · exact ⟨6823, by norm_num⟩
  · exact ⟨13711, by norm_num⟩
  · exact ⟨5153, by norm_num⟩
  · exact ⟨8629, by norm_num⟩
  · exact ⟨1753, by norm_num⟩
  · exact ⟨19381, by norm_num⟩
  · exact ⟨5297, by norm_num⟩
  · exact ⟨3547, by norm_num⟩
  · exact ⟨5441, by norm_num⟩
  · exact ⟨3643, by norm_num⟩
  · exact ⟨7351, by norm_num⟩
  · exact ⟨5573, by norm_num⟩
  · exact ⟨1873, by norm_num⟩
  · exact ⟨16937, by norm_num⟩
  · exact ⟨22727, by norm_num⟩
  · exact ⟨5717, by norm_num⟩
  · exact ⟨1933, by norm_num⟩
  · exact ⟨17477, by norm_num⟩
  · exact ⟨3907, by norm_num⟩
  · exact ⟨3931, by norm_num⟩
  · exact ⟨7927, by norm_num⟩
  · exact ⟨1993, by norm_num⟩

theorem small_companions (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (h : p ≤ 1000) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1 := by
  have bound : p / 256 ≤ 3 := by omega
  interval_cases hblock : p / 256
  · exact block0 p hp hne (by omega) (by omega)
  · exact block1 p hp (by omega) (by omega)
  · exact block2 p hp (by omega) (by omega)
  · exact block3 p hp (by omega) (by omega)

end PrimeCompanionsSmall

namespace OMA.R_oeis_a304822_R1_H2_R1

/-- A prime in the class -1 mod p before p², for odd primes beyond the finite certificate. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 1000 < p →
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1

/-- Total p-adic multiplicity contributed by earlier prime companions, at higher powers. -/
def H2 : Prop := ∀ p a : ℕ, p.Prime → p ≠ 2 → 2 ≤ a →
    a ≤ ∑ j ∈ Finset.range (p^(a+1)-1),
      if (j+1).Prime ∧ 5 ≤ j+1 then (j+1+1).factorization p else 0

theorem exact_criterion_from_finite
    (finite : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 1000 →
      ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q < p^2 ∧ p ∣ q+1) :
    OMA.R_oeis_a304822_R1.H2 ↔ H1 ∧ H2 := by
  let companion := fun j : ℕ => if (j+1).Prime ∧ 5 ≤ j+1 then j+1+1 else 1
  let A := fun n : ℕ => 2 * ∏ j ∈ Finset.range (n-1), companion j
  have weight (j : ℕ) : companion j = if (j+1).Prime ∧ 5 ≤ j+1 then j+1+1 else 1 := rfl
  have product (n : ℕ) : A n = 2 * ∏ j ∈ Finset.range (n-1), companion j := rfl
  have pos := PrimeCover.accum_positive weight product
  have translate : OMA.R_oeis_a304822_R1.H2 ↔
      ∀ n : ℕ, 0 < n → ∃ s : ℕ, (s=1 ∨ s.Prime) ∧ n ∣ s*A n := by
    constructor
    · intro h n hn
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      simpa [A,companion] using h k
    · intro h k
      simpa [A,companion] using h (k+1) (Nat.succ_pos k)
  rw [translate]
  constructor
  · intro cover
    have pure (p a : ℕ) (hp : p.Prime) : p^a ∣ A (p^(a+1)) :=
      PrimeCover.power_of_cover (pos _) hp (cover _ (pow_pos hp.pos _))
    constructor
    · intro p hp large
      exact (PrimeCover.one_factor weight product hp (by omega)).1 (by simpa using pure p 1 hp)
    · intro p a hp oddp ha
      rw [← PrimeCover.weighted_count weight product hp oddp]
      exact (hp.pow_dvd_iff_le_factorization (pos _).ne').1 (pure p a hp)
  · rintro ⟨square,higher⟩
    apply PrimeCover.cover_of_prime_powers A pos (PrimeCover.accum_mono product)
    intro p a hp ha
    by_cases evenp : p = 2
    · subst p
      exact ProgressiveProductParam.two_pow_dvd_cutoff weight product a
    by_cases first : a = 1
    · subst a
      rw [pow_one]
      apply (PrimeCover.one_factor weight product hp evenp).2
      by_cases small : p ≤ 1000
      · exact finite p hp evenp small
      · exact square p hp (by omega)
    · rw [hp.pow_dvd_iff_le_factorization (pos _).ne',PrimeCover.weighted_count weight product hp evenp]
      exact higher p a hp evenp (by omega)

/-- The square-companion and higher-multiplicity bounds are necessary and sufficient. -/
theorem exact_criterion : OMA.R_oeis_a304822_R1.H2 ↔ H1 ∧ H2 :=
  exact_criterion_from_finite PrimeCompanionsSmall.small_companions

theorem main : H1 → H2 → OMA.R_oeis_a304822_R1.H2 :=
  fun square higher => exact_criterion.mpr ⟨square, higher⟩

end OMA.R_oeis_a304822_R1_H2_R1
