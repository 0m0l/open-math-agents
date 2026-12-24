import OMAReductions.R_oeis_a374464_R1
import Mathlib

/-!
# A large odd prime in the divisor sum of an odd prime power

For H3 of @ilakkmanoharan's reduction of OEIS A374464 (#188764), use the
cyclotomic factor with index a + 1. Its size forces a prime outside the
index. For odd bases the prime 2 requires a separate argument. It occurs
only at a power-of-two index and then has multiplicity one for index ≥ 3.

Adapted by @pankajarm from proofs/Erdos1052.erdos_1052.R5.H1.lean
(blob e76bc75edbefcf30d691ba7ebc27e7a99209574f). The largest-prime,
P_lemma and factorization arguments are due to @sebastianbachmaier,
via @JamesSlash and @Hankyone, shortened by @yongukpark.
-/

open Polynomial

namespace OMA.ShiftedDivisor

/-- The largest prime factor of `n` (`0` when there is none). -/
def maxPF (n : ℕ) : ℕ := n.primeFactors.sup id

lemma maxPF_mem {n : ℕ} (h : 1 < n) : maxPF n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [maxPF, hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (maxPF n).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : maxPF n ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ maxPF n :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma P_lemma (a : ℤ) (ha : 2 ≤ |a|) (m q : ℕ) (hm : 0 < m) (hq : q.Prime) (hq2 : q ≠ 2)
    (hqm : q ∣ m) (hqd : (q : ℤ) ∣ eval a (cyclotomic m ℤ)) :
    (∀ t, t.Prime → t ∣ m → t ≤ q) ∧ ¬ ((q : ℤ) ^ 2 ∣ eval a (cyclotomic m ℤ)) := by
  have := Fact.mk hq
  obtain ⟨s, m', hm'q, hmeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' q hq.one_lt.ne'
  have hm'0 : m' ≠ 0 := by rintro rfl; simp at hmeq; omega
  have : NeZero (m' : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm'q⟩
  have hroot : IsRoot (cyclotomic (q ^ s * m') (ZMod q)) (a : ZMod q) := by
    rw [IsRoot.def, ← hmeq]
    have := cyclotomic.eval_apply a m (Int.castRingHom (ZMod q))
    simp only [eq_intCast] at this
    rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hqd
  have hprim : IsPrimitiveRoot (a : ZMod q) m' :=
    (isRoot_cyclotomic_prime_pow_mul_iff_of_charP).1 hroot
  have ha0 : (a : ZMod q) ≠ 0 := hprim.ne_zero hm'0
  have hdvd : m' ∣ q - 1 := by
    rw [hprim.eq_orderOf]; exact ZMod.orderOf_dvd_card_sub_one ha0
  have hm'le : m' ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
  refine ⟨fun t ht htm => ?_, ?_⟩
  · rw [hmeq] at htm
    rcases (Nat.Prime.dvd_mul ht).1 htm with h | h
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht hq).1 (ht.dvd_of_dvd_pow h))
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm'0) h; omega
  · have hs : s ≠ 0 := by
      rintro rfl; simp at hmeq; exact hm'q (hmeq ▸ hqm)
    have hmd : m = (q ^ (s - 1) * m') * q := by
      rw [hmeq]
      obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
      simp [pow_succ]; ring
    have hdpos : 0 < q ^ (s - 1) * m' := by
      have := hq.pos; positivity
    have hb1 : (q : ℤ) ∣ a ^ (q ^ (s - 1) * m') - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [mul_comm, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    obtain ⟨c, hc⟩ := hb1
    have hbne : a ^ (q ^ (s - 1) * m') - 1 ≠ 0 := by
      intro h0
      have h2 : |a ^ (q ^ (s - 1) * m')| = |a| ^ (q ^ (s - 1) * m') := abs_pow _ _
      have h3 : (2:ℤ) ≤ |a| ^ (q ^ (s - 1) * m') :=
        le_trans ha (le_self_pow₀ (by linarith) hdpos.ne')
      rw [show a ^ (q ^ (s - 1) * m') = 1 by linarith] at h2
      simp at h2; linarith
    have hdiv : (a ^ (q ^ (s - 1) * m') - 1) * eval a (cyclotomic m ℤ) ∣
        (a ^ (q ^ (s - 1) * m')) ^ q - 1 := by
      have hmem : q ^ (s - 1) * m' ∈ m.properDivisors := by
        rw [Nat.mem_properDivisors]; refine ⟨⟨q, hmd⟩, ?_⟩
        rw [hmd]; have := hq.two_le
        nlinarith
      have := eval_dvd (x := a) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hmem)
      rw [← pow_mul, ← hmd]
      simpa [eval_mul, eval_sub, eval_pow, eval_X, eval_one] using this
    have hS : eval a (cyclotomic m ℤ) ∣ ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
      have hgeom : (a ^ (q ^ (s - 1) * m')) ^ q - 1 = (a ^ (q ^ (s - 1) * m') - 1) *
          ∑ i ∈ Finset.range q, (a ^ (q ^ (s - 1) * m')) ^ i := by
        rw [← geom_sum_mul]; ring
      rw [hgeom] at hdiv
      exact (mul_dvd_mul_iff_left hbne).1 hdiv
    have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) 1 c (hq.odd_of_ne_two hq2)
    simp only [one_pow, mul_one] at key
    rw [show (1:ℤ) + q * c = a ^ (q ^ (s - 1) * m') by linarith] at key
    intro hsq
    have h3 : (q:ℤ) ^ 2 ∣ (q : ℤ) := by
      have := (dvd_sub (hsq.trans hS) key)
      simpa using this
    have h4 : q ^ 2 ∣ q := by exact_mod_cast h3
    have := Nat.le_of_dvd hq.pos h4
    have := hq.two_le
    nlinarith

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (maxPF n) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma large_value (q n : ℕ) (hq : 3 ≤ q) (hn : 3 ≤ n) :
    maxPF n < (eval (q : ℤ) (cyclotomic n ℤ)).natAbs := by
  have hn' : 1 < n := by omega
  have hφ : Nat.totient (maxPF n) ≤ Nat.totient n :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
      (Nat.totient_dvd_of_dvd (maxPF_dvd hn'))
  rw [Nat.totient_prime (prime_maxPF n hn')] at hφ
  calc
    maxPF n ≤ 2 ^ Nat.totient n := by
      have hpow := (Nat.totient n).lt_two_pow_self
      omega
    _ ≤ (q - 1) ^ Nat.totient n := Nat.pow_le_pow_left (by omega) _
    _ < _ := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn' (by omega)

-- Prime-to-2 extraction adapted from P_lemma in Erdos1052.erdos_1052.R5.H1
-- (@yongukpark, @Hankyone, @JamesSlash, @sebastianbachmaier).
lemma two_case (q n : ℕ) (hq : Odd q) (hn : 3 ≤ n)
    (hd : (2 : ℤ) ∣ eval (q : ℤ) (cyclotomic n ℤ)) :
    (∀ t : ℕ, t.Prime → t ∣ n → t ≤ 2) ∧
      ¬ ((2 : ℤ)^2 ∣ eval (q : ℤ) (cyclotomic n ℤ)) := by
  obtain ⟨s, m, hm, hnm⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) 2 (by decide)
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have : NeZero (m : ZMod 2) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hm⟩
  have hroot : IsRoot (cyclotomic (2 ^ s * m) (ZMod 2)) ((q : ℤ) : ZMod 2) := by
    rw [IsRoot.def, ← hnm]
    have h := cyclotomic.eval_apply (q : ℤ) n (Int.castRingHom (ZMod 2))
    simp only [eq_intCast] at h
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hd
  have hprim : IsPrimitiveRoot ((q : ℤ) : ZMod 2) m :=
    isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp hroot
  have hm1 : m ∣ 2 - 1 := by
    rw [hprim.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one (hprim.ne_zero hm0)
  have hm' : m = 1 := Nat.eq_one_of_dvd_one hm1
  rw [hm', mul_one] at hnm
  refine ⟨fun t ht ht' => ?_, ?_⟩
  · rw [hnm] at ht'
    exact le_of_eq ((Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).mp (ht.dvd_of_dvd_pow ht'))
  · rcases s with _ | _ | k
    · norm_num at hnm; omega
    · norm_num at hnm; omega
    · rw [hnm, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two, Finset.sum_range_succ,
        Finset.sum_range_one, pow_zero, pow_one, eval_add, eval_one, eval_pow, eval_X,
        pow_succ 2 k, pow_mul]
      have hodd : Odd ((q : ℤ) ^ (2 ^ k)) := by exact_mod_cast hq.pow (n := 2 ^ k)
      obtain ⟨u, hu⟩ := hodd
      rw [hu, show 1 + (2*u + 1)^2 = 4*(u^2+u) + 2 by ring]
      norm_num

/-- If all primes in the cyclotomic value divided the index, they would
all be the largest prime of the index, occurring only once. -/
lemma new_prime (q n : ℕ) (hq : 3 ≤ q) (ho : Odd q) (hn : 3 ≤ n) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (eval (q : ℤ) (cyclotomic n ℤ)).natAbs ∧ ¬ r ∣ n := by
  have hlarge := large_value q n hq hn
  have hN1 := lt_trans (prime_maxPF n (by omega)).one_lt hlarge
  by_contra! hall
  have hle : (eval (q : ℤ) (cyclotomic n ℤ)).natAbs ≤ maxPF n ^ 1 := by
    apply le_of_prime_factors _ n 1 hN1 (by omega)
    intro r hr hdiv
    have hrn := hall r hr hdiv
    have hd : (r : ℤ) ∣ eval (q : ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hdiv
    have hkey : (∀ t : ℕ, t.Prime → t ∣ n → t ≤ r) ∧
        ¬ ((r : ℤ) ^ 2 ∣ eval (q : ℤ) (cyclotomic n ℤ)) := by
      by_cases he : r = 2
      · subst r
        exact two_case q n ho hn (by simpa using hd)
      exact P_lemma q (by rw [abs_of_nonneg (Int.natCast_nonneg q)]; omega) n r (by omega) hr he hrn hd
    refine ⟨hrn, hkey.1, ?_⟩
    by_contra! hf
    apply hkey.2
    have : r ^ 2 ∣ (eval (q : ℤ) (cyclotomic n ℤ)).natAbs :=
      (hr.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  rw [pow_one] at hle
  exact (not_lt_of_ge hle) hlarge

end OMA.ShiftedDivisor

theorem OMA.solution : OMA.R_oeis_a374464_R1.H3 := by
  intro q a hq ho ha
  have hq3 : 3 ≤ q := by have := hq.two_le; obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨r, hr, hd, hnd⟩ := OMA.ShiftedDivisor.new_prime q (a + 1) hq3 ho (by omega)
  have := Fact.mk hr
  have : NeZero ((a + 1 : ℕ) : ZMod r) :=
    ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd⟩
  have hroot : IsRoot (cyclotomic (a + 1) (ZMod r)) ((q : ℤ) : ZMod r) := by
    rw [IsRoot.def]
    have h := cyclotomic.eval_apply (q : ℤ) (a + 1) (Int.castRingHom (ZMod r))
    simp only [eq_intCast] at h
    rw [h, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.2 hd
  have hp := (isRoot_cyclotomic_iff).1 hroot
  have horder : a + 1 ∣ r - 1 := by
    rw [hp.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one (hp.ne_zero (by omega))
  have := Nat.le_of_dvd (by have := hr.two_le; omega) horder
  refine ⟨r, hr, hr.odd_of_ne_two (by omega), ?_, by omega⟩
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
  have hgeom := eval_dvd (x := (q : ℤ))
    (cyclotomic_dvd_geom_sum_of_dvd ℤ (dvd_refl (a + 1)) (by omega))
  have hs := (Int.natCast_dvd.2 hd).trans hgeom
  simp only [eval_finsetSum, eval_pow, eval_X] at hs
  exact_mod_cast hs
