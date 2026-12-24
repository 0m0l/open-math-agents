import OMAReductions.R_oeis_a396456_R1
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.Primorial


namespace PrimeCompleteMersenne
open OMA.S_oeis_a396456

private theorem downward {b m p q : ℕ} (hc : PrimeComplete (2^b*(2^m-1)))
    (hp : p.Prime) (hp2 : ¬ p ∣ 2) (hq : q.Prime) (hqM : q ∣ 2^m-1) (hle : p ≤ q) :
    p ∣ 2^m-1 :=
  (hp.dvd_mul.mp (hc.2 p q hp hq (dvd_mul_of_dvd_right hqM _) hle)).resolve_left
    (fun h => hp2 (hp.dvd_of_dvd_pow h))

private theorem period {p d n : ℕ} (h : 2^d ≡ 1 [MOD p]) :
    2^n ≡ 2^(n%d) [MOD p] := by
  calc
    2^n = 2^(n%d)*(2^d)^(n/d) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
    _ ≡ 2^(n%d)*1^(n/d) [MOD p] := (h.pow (n/d)).mul_left _
    _ = _ := by simp

private theorem order_dvd {p d n : ℕ} (hd : 0 < d) (hper : 2^d ≡ 1 [MOD p])
    (hfirst : ∀ i : Fin d, 2^i.val % p = 1 % p → i.val = 0)
    (h : p ∣ 2^n-1) : d ∣ n := by
  have hn := ((Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide))).mpr h).symm
  have hc := (period (n := n) hper).symm.trans hn
  exact Nat.dvd_of_mod_eq_zero (hfirst ⟨_,Nat.mod_lt n hd⟩ hc)

private theorem odd_part_large {t : ℕ} (ht : Odd t) (h3 : 3 ≤ t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2^t-1 ∧ 7 ≤ q := by
  have ht2 : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
  have he : ¬2 ∣ t := fun h => (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr h)
  have hsize : 7 ≤ 2^t-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) h3; omega
  let q := (2^t-1).minFac
  have hp : q.Prime := Nat.minFac_prime (by omega)
  have hq : q ∣ 2^t-1 := Nat.minFac_dvd _
  refine ⟨q,hp,hq,?_⟩
  by_contra! hsmall
  have hlow := hp.two_le
  interval_cases q
  · omega
  · exact he (order_dvd (d := 2) (by decide) (by decide) (by decide) hq)
  · exact (by decide : ¬Nat.Prime 4) hp
  · exact he (dvd_trans (by decide : 2 ∣ 4)
      (order_dvd (d := 4) (by decide) (by decide) (by decide) hq))
  · exact (by decide : ¬Nat.Prime 6) hp

private theorem small_or_large_prime {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨ ∃ q : ℕ, q.Prime ∧ q ∣ 2^m-1 ∧ 7 ≤ q := by
  by_cases hm : m=0
  · subst m
    simpa using hc.1
  obtain ⟨k,t,ht,hform⟩ := Nat.exists_eq_two_pow_mul_odd hm
  by_cases h : t=1
  · rw [h,mul_one] at hform
    by_cases hk : k<3
    · interval_cases k <;> norm_num at hform <;> omega
    · right; right; right
      have h8 : 8 ∣ m := hform ▸ (pow_dvd_pow 2 (show 3 ≤ k by omega))
      exact ⟨17,by decide,dvd_trans (by decide : 17 ∣ 2^8-1)
        (Nat.pow_sub_one_dvd_pow_sub_one 2 h8),by decide⟩
  · right; right; right
    obtain ⟨s,hs⟩ := ht
    obtain ⟨q,hq,hd,hbig⟩ := odd_part_large (t := t) ⟨s,hs⟩ (by omega)
    exact ⟨q,hq,dvd_trans hd (Nat.pow_sub_one_dvd_pow_sub_one 2
      (show t ∣ m by rw [hform]; exact dvd_mul_left _ _)),hbig⟩

set_option maxRecDepth 8192 in
/-- A nonexceptional exponent must be a multiple of 127 and every odd prime up
to the Mersenne prime of exponent 127 must divide the original Mersenne number. -/
theorem prime_barrier {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨
      (127 ∣ m ∧ ∀ p : ℕ, p.Prime → 2 < p → p ≤ 2^127-1 → p ∣ 2^m-1) := by
  rcases small_or_large_prime hc with h|h|h|⟨q,hq,hd,hbig⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  have h7 := downward hc (p := 7) (by decide) (by decide) hq hd hbig
  have h5 := downward hc (p := 5) (by decide) (by decide) hq hd (by omega)
  have h3m := order_dvd (d := 3) (by decide) (by decide) (by decide) h7
  have h4m := order_dvd (d := 4) (by decide) (by decide) (by decide) h5
  have h12 : 12 ∣ m := by omega
  have h13 := dvd_trans (by decide : 13 ∣ 2^12-1) (Nat.pow_sub_one_dvd_pow_sub_one 2 h12)
  have h11 := downward hc (p := 11) (by decide) (by decide) (by decide) h13 (by decide)
  have h10m := order_dvd (d := 10) (by decide) (by decide) (by decide) h11
  have h60 : 60 ∣ m := by omega
  have h1321 := dvd_trans (by decide : 1321 ∣ 2^60-1) (Nat.pow_sub_one_dvd_pow_sub_one 2 h60)
  have h509 := downward hc (p := 509) (by norm_num) (by decide) (by norm_num) h1321 (by decide)
  have h508 := order_dvd (d := 508) (by decide) (by decide +kernel) (by decide +kernel) h509
  have h127 : 127 ∣ m := dvd_trans (by decide : 127 ∣ 508) h508
  refine ⟨h127,?_⟩
  intro p hp hlarge hle
  have hM : (mersenne 127).Prime := lucas_lehmer_sufficiency _ (by simp) (by norm_num)
  exact downward hc hp (fun h => (Nat.le_of_dvd (by decide : 0<2) h).not_gt hlarge)
    hM (Nat.pow_sub_one_dvd_pow_sub_one 2 h127) hle

end PrimeCompleteMersenne

namespace PrimeCompleteMersenne
open OMA.S_oeis_a396456

/-- A common prime divisor of M_r and M_m forces r to divide m when r is prime. -/
theorem prime_exponent_of_shared_factor {r m q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hqr : q ∣ 2^r-1) (hqm : q ∣ 2^m-1) : r ∣ m := by
  by_contra hn
  have hc := (hr.coprime_iff_not_dvd.mpr hn).gcd_eq_one
  have hd := Nat.dvd_gcd hqr hqm
  rw [Nat.pow_sub_one_gcd_pow_sub_one,hc] at hd
  exact hq.not_dvd_one (by simpa using hd)

private theorem primorial_of_primes {k x : ℕ} (h : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ x) :
    primorial k ∣ x := by
  unfold primorial
  apply Finset.prod_primes_dvd
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.prime
  · intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_filter.mp hp
    exact h p hr (Finset.mem_range_succ_iff.mp hl)

/-- Every possible exceptional exponent is a multiple of the primorial of 127. -/
theorem primorial_barrier {b m : ℕ} (hc : PrimeComplete (2^b*(2^m-1))) :
    m=1 ∨ m=2 ∨ m=4 ∨ primorial 127 ∣ m := by
  rcases prime_barrier hc with h|h|h|⟨_,allp⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  right; right; right
  apply primorial_of_primes
  intro r hr hrle
  have hr2 := hr.two_le
  have hM : 3 ≤ 2^r-1 := by have := Nat.pow_le_pow_right (by decide : 0<2) hr2; omega
  let q := (2^r-1).minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hd : q ∣ 2^r-1 := Nat.minFac_dvd _
  have hodd : ¬2 ∣ 2^r-1 := by have := dvd_pow_self 2 hr.ne_zero; omega
  have h2 : 2 < q := by
    have := hq.two_le
    exact lt_of_le_of_ne this (fun e => hodd (e ▸ hd))
  have hle : q ≤ 2^127-1 := (Nat.le_of_dvd (by omega) hd).trans
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2) hrle) 1)
  exact prime_exponent_of_shared_factor hr hq hd (allp q hq h2 hle)

/-- A prime divisor at or above k forces every prime up to k into twice the odd part. -/
theorem primorial_dvd_twice {b m q k : ℕ} (hc : PrimeComplete (2^b*(2^m-1)))
    (hq : q.Prime) (hd : q ∣ 2^m-1) (hk : k ≤ q) :
    primorial k ∣ 2*(2^m-1) := by
  apply primorial_of_primes
  intro p hp hpk
  by_cases h : p=2
  · subst p
    exact dvd_mul_right _ _
  · have hnot : ¬p ∣ 2 := fun hh => h ((Nat.dvd_prime Nat.prime_two).mp hh |>.resolve_left hp.ne_one)
    exact dvd_mul_of_dvd_right (downward hc hp hnot hq hd (hpk.trans hk)) 2

end PrimeCompleteMersenne

namespace OMA.R_oeis_a396456_R1_H1_R1
open OMA.S_oeis_a396456
open PrimeCompleteMersenne

/-- The large-prime-factor consequence of Bang's primitive divisor theorem,
restricted to positive multiples of the primorial of 127. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → primorial 127 ∣ m →
  ∃ q : ℕ, q.Prime ∧ q ∣ 2^m-1 ∧ m ≤ q

/-- An explicit primorial lower bound at positive multiples of the primorial of 127. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → primorial 127 ∣ m → 2*(2^m-1) < primorial m

theorem main : H1 → H2 → OMA.R_oeis_a396456_R1.H1 := by
  intro hprime hgrowth b m _ hc
  rcases primorial_barrier hc with h|h|h|hd
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  have hm : 0 < m := by
    by_contra! h
    have hz : m=0 := by omega
    subst m
    simpa using hc.1
  obtain ⟨q,hq,hqm,hle⟩ := hprime m hm hd
  have hpos : 0 < 2*(2^m-1) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) hm
    omega
  exact False.elim ((hgrowth m hm hd).not_ge (Nat.le_of_dvd hpos (primorial_dvd_twice hc hq hqm hle)))

end OMA.R_oeis_a396456_R1_H1_R1
