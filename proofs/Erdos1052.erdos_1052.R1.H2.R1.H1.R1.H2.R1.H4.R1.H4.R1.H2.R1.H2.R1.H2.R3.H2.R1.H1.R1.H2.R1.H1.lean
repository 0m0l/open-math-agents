import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
The binary component of a unitary-perfect number supplies prime divisors of
4^d+1 for odd indices d dividing half its binary valuation. Ordinary prime
components supply divisors of their successors. The certificates below
exclude the small cofactor primes by repeated ordinary suppliers, square
divisors, or the canonical congruence obstruction. The order and binary
balance arguments derive from the existing Erdős 1052 reduction tree,
including #171403. Numerical witnesses and supplier chains are verified
in the kernel.
-/

namespace Residual3761Certificate

namespace Ancestors.R_Erdos1052_erdos_1052_R1

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs


end Ancestors.R_Erdos1052_erdos_1052_R1

namespace Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩

theorem odd_dvd {n x : ℕ} (hx : Nat.Coprime x 2) (h : x ∣ 2 * n) : x ∣ n :=
  hx.dvd_of_dvd_mul_left h

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← Ancestors.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← Ancestors.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at this

theorem fac_one {n p : ℕ} (hn : n ≠ 0) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (hp : p ∈ n.primeFactors) (h2 : p ≠ 2) (hz : p ≠ 53) : n.factorization p = 1 := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have h1 : 1 ≤ n.factorization p :=
    (hpr.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have h2le : 2 ≤ n.factorization p := by omega
  have hsq : p ^ 2 ∣ n := (hpr.pow_dvd_iff_le_factorization hn).mpr h2le
  exact hz ((hS p).mp ⟨hpr, h2, hsq⟩)
end Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

namespace Repeated53Levels

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]

end Repeated53Levels

namespace BinaryResidualTripleExclusions

open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem child {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n S)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (pr : r.Prime) (r2 : r ≠ 2) (divisor : r ∣ q+1) : r ∈ n.primeFactors :=
  mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 qz divisor).trans (single_dvd h qm)))

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime11374631 : Nat.Prime 11374631 :=
  Repeated53Levels.prime_of_lucas 11374631 7 6 [(2,1), (5,1), (41,1), (27743,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 27743))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime159421 : Nat.Prime 159421 :=
  Repeated53Levels.prime_of_lucas 159421 6 5 [(2,2), (3,1), (5,1), (2657,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 2657))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime235734677622601 : Nat.Prime 235734677622601 :=
  Repeated53Levels.prime_of_lucas 235734677622601 7 12 [(2,3), (3,1), (5,2), (13,1), (2657,1), (11374631,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 2657)
      · exact prime11374631)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime781505713 : Nat.Prime 781505713 :=
  Repeated53Levels.prime_of_lucas 781505713 5 8 [(2,4), (3,3), (13,1), (37,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime45605887 : Nat.Prime 45605887 :=
  Repeated53Levels.prime_of_lucas 45605887 3 7 [(2,1), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime91211773 : Nat.Prime 91211773 :=
  Repeated53Levels.prime_of_lucas 91211773 5 7 [(2,2), (3,1), (43,1), (47,1), (3761,1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 3761))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The first binary seed at index 7971 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_7971_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 159421 ∧ ¬ S 79 ∧ ¬ S 1009 ∧ ¬ S 5) : ¬7971 ∣ m := by
  rintro hd
  obtain ⟨h159421, h79, h1009, h5⟩ := ordinary
  have m159421 : 159421 ∈ n.primeFactors := source h hb om hd prime159421 (by decide) (by decide +kernel)
  have m79 : 79 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 79) (by decide) (by decide)
  have m1009 : 1009 ∈ n.primeFactors := child h only m159421 (by decide) h159421 (by norm_num : Nat.Prime 1009) (by decide) (by decide)
  have sqr : 5^2 ∣ n := collide h m79 m1009 (by decide) (by norm_num : Nat.Prime 5) (by decide)
    (edge h only m79 (by decide) h79 (by decide))
    (edge h only m1009 (by decide) h1009 (by decide))
  exact h5 (only 5 (by norm_num : Nat.Prime 5) (by decide) sqr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- The first binary seed at index 11283 excludes that index whenever its
ordinary chain and its repeated recipient avoid the allowed support. -/
theorem excludes_11283_of_support {n m : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q)
    (hb : n.factorization 2 = 2*m) (om : Odd m)
    (ordinary : ¬ S 781505713 ∧ ¬ S 12539 ∧ ¬ S 11) : ¬11283 ∣ m := by
  rintro hd
  obtain ⟨h781505713, h12539, h11⟩ := ordinary
  have m781505713 : 781505713 ∈ n.primeFactors := source h hb om hd prime781505713 (by decide) (by decide +kernel)
  have m12539 : 12539 ∈ n.primeFactors := child h only m781505713 (by decide) h781505713 (by norm_num : Nat.Prime 12539) (by decide) (by decide)
  have sqr : 11^2 ∣ n := collide h m781505713 m12539 (by decide) (by norm_num : Nat.Prime 11) (by decide)
    (edge h only m781505713 (by decide) h781505713 (by decide))
    (edge h only m12539 (by decide) h12539 (by decide))
  exact h11 (only 11 (by norm_num : Nat.Prime 11) (by decide) sqr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- Both triple residuals are excluded for every possible repeated odd prime. -/
theorem exclusions {n m z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = z)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : (¬7971 ∣ m) ∧ (¬11283 ∣ m) := by
  constructor
  · intro hd
    by_cases good : 159421 ≠ z ∧ 79 ≠ z ∧ 1009 ≠ z ∧ 5 ≠ z
    · exact excludes_7971_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m235734677622601 : 235734677622601 ∈ n.primeFactors := source h hb om hd prime235734677622601 (by decide) (by decide +kernel)
      have m17 : 17 ∈ n.primeFactors := child h only m235734677622601 (by decide) (by omega) (by norm_num : Nat.Prime 17) (by decide) (by decide)
      have sqr : 3^2 ∣ n := odd_dvd (by decide : Nat.Coprime (3^2) 2)
        ((edge h only m17 (by decide) (by omega) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17))
      have := only 3 Nat.prime_three (by decide) sqr
      omega
  · intro hd
    by_cases good : 781505713 ≠ z ∧ 12539 ≠ z ∧ 11 ≠ z
    · exact excludes_11283_of_support (S := fun q => q = z) h only hb om good hd
    ·
      have m91211773 : 91211773 ∈ n.primeFactors := source h hb om hd prime91211773 (by decide) (by decide +kernel)
      have m45605887 : 45605887 ∈ n.primeFactors := child h only m91211773 (by decide) (by omega) prime45605887 (by decide) (by decide)
      have m44537 : 44537 ∈ n.primeFactors := child h only m45605887 (by decide) (by omega) (by norm_num : Nat.Prime 44537) (by decide) (by decide)
      have m571 : 571 ∈ n.primeFactors := child h only m44537 (by decide) (by omega) (by norm_num : Nat.Prime 571) (by decide) (by decide)
      have sqr : 13^2 ∣ n := collide h m44537 m571 (by decide) (by norm_num : Nat.Prime 13) (by decide)
        (edge h only m44537 (by decide) (by omega) (by decide))
        (edge h only m571 (by decide) (by omega) (by decide))
      have := only 13 (by norm_num : Nat.Prime 13) (by decide) sqr
      omega

end BinaryResidualTripleExclusions


namespace Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace EventAurif

private theorem prime_two_mod_three (n : ℕ) :
    n % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ p ∣ n := by
  induction n using Nat.recOnMul with
  | zero => intro h; omega
  | one => intro h; omega
  | prime p hp => exact fun h => ⟨p, hp, h, dvd_rfl⟩
  | mul a b ha hb =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hf
      have hex : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hey : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases hex with hx | hx <;> rcases hey with hy | hy <;> simp [hx, hy] at h
    rcases hor with h | h
    · obtain ⟨p, hp, hm, hd⟩ := ha h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_left hd b⟩
    · obtain ⟨p, hp, hm, hd⟩ := hb h
      exact ⟨p, hp, hm, dvd_mul_of_dvd_right hd a⟩

private theorem from_factor {m n : ℕ} (h3 : m % 3 = 2) (h5 : m % 5 ≠ 0)
    (h : m ∣ n) : ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ n := by
  obtain ⟨p, hp, hm, hd⟩ := prime_two_mod_three m h3
  refine ⟨p, hp, ?_, hm, hd.trans h⟩
  rintro rfl
  exact h5 (Nat.mod_eq_zero_of_dvd hd)

theorem aurif_prime (d : ℕ) (hr : d % 8 = 5 ∨ d % 8 = 7) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 5 ∧ p % 3 = 2 ∧ p ∣ 2 ^ (2 * d) + 1 := by
  let k := d / 8
  let j := 16 ^ k / 15
  have hmod : 16 ^ k ≡ 1 [MOD 15] := by
    simpa using (show 16 ≡ 1 [MOD 15] by decide).pow k
  have hrep : 16 ^ k = 15 * j + 1 := by
    change 16 ^ k % 15 = 1 % 15 at hmod
    dsimp [j]
    omega
  rcases hr with h | h
  · let m := 7200 * j^2 + 1080 * j + 41
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨7200 * j^2 + 840 * j + 25, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 10 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 1024 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring
  · let m := 28800 * j^2 + 3600 * j + 113
    apply from_factor (m := m)
    · dsimp [m]; omega
    · dsimp [m]; omega
    · refine ⟨28800 * j^2 + 4080 * j + 145, ?_⟩
      have hex : 2 * d = (4 * k) * 4 + 14 := by dsimp [k]; omega
      rw [hex, pow_add, pow_mul, pow_mul]
      change (16 ^ k) ^ 4 * 16384 + 1 = m * _
      rw [hrep]
      dsimp [m]
      ring

end EventAurif
end Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1

namespace Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
theorem four_mul_prime_dvd_pred {p q : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hq : q.Prime)
    (hq5 : q ≠ 5) (hdvd : q ∣ 4 ^ p + 1) : 4 * p ∣ q - 1 := by
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h24 : 2 ∣ 4 ^ p := dvd_trans (by norm_num : 2 ∣ 4) (dvd_pow_self 4 (by omega))
    exact absurd ((Nat.dvd_add_right h24).mp hdvd) (by norm_num)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have hmod : (4 ^ p + 1) % 3 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hdvd2 : q ∣ 2 ^ (2 * p) + 1 := by
    rwa [pow_mul, show 2 ^ 2 = 4 by norm_num]
  have h1 : (2 : ZMod q) ^ (2 * p) = -1 := by
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 * p) + 1) q).mpr hdvd2
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h0
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp h0'))
  have hnot2p : (2 : ZMod q) ^ (2 * p) ≠ 1 := by
    rw [h1]
    intro h11
    apply hne0
    linear_combination (-1 : ZMod q) * h11
  have hfin : (2 : ZMod q) ^ (4 * p) = 1 := by
    rw [show 4 * p = 2 * p + 2 * p by omega, pow_add, h1]
    norm_num
  have hnot4 : (2 : ZMod q) ^ 4 ≠ 1 := by
    intro h4
    have h15 : ((15 : ℕ) : ZMod q) = 0 := by
      have hsub : (2 : ZMod q) ^ 4 - 1 = 0 := sub_eq_zero.mpr h4
      norm_num at hsub
      exact_mod_cast hsub
    have hd15 : q ∣ 15 := (ZMod.natCast_eq_zero_iff 15 q).mp h15
    have hle15 : q ≤ 15 := Nat.le_of_dvd (by norm_num) hd15
    interval_cases q <;> contradiction
  set d := orderOf (2 : ZMod q)
  have hd4p : d ∣ 4 * p := orderOf_dvd_iff_pow_eq_one.mpr hfin
  have hnd2p : ¬ d ∣ 2 * p := mt orderOf_dvd_iff_pow_eq_one.mp hnot2p
  have hnd4 : ¬ d ∣ 4 := mt orderOf_dvd_iff_pow_eq_one.mp hnot4
  have hpd : p ∣ d := by
    by_contra hnp
    have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hnp).symm
    rw [mul_comm 4 p] at hd4p
    exact hnd4 (hcop.dvd_of_dvd_mul_left hd4p)
  obtain ⟨c, hdc⟩ := hpd
  rw [hdc, mul_comm 4 p] at hd4p
  have hc4 : c ∣ 4 := (mul_dvd_mul_iff_left hp.ne_zero).mp hd4p
  have hc2 : ¬ c ∣ 2 := fun h => hnd2p (by rw [hdc, mul_comm 2 p]; exact mul_dvd_mul_left p h)
  have hcle4 : c ≤ 4 := Nat.le_of_dvd (by norm_num) hc4
  have hc_eq : c = 4 := by
    interval_cases c
    · norm_num at hc4
    · norm_num at hc2
    · norm_num at hc2
    · norm_num at hc4
    · rfl
  have hd_eq : d = 4 * p := by rw [hdc, hc_eq, mul_comm]
  rw [← hd_eq]
  exact ZMod.orderOf_dvd_card_sub_one hne0


end Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3


namespace BinarySmallResidues

-- The ordinary source and collision lemmas are the ones used for the residual multiplicity exclusions.
open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private abbrev exceptional (r : ℕ) : Prop := r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem excludes_of_seed {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (ordinary : ¬ exceptional q)
    (res : 3 ∣ q+1) (seed : q ∣ 2^(2*d)+1) : ¬ d ∣ m := by
  intro hd
  have mq := source h hb om hd pq q2 seed
  have m5 : 5 ∈ n.primeFactors :=
    source (d := 1) h hb om (one_dvd m) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have sqr : 3^2 ∣ n := collide h mq m5 q5 Nat.prime_three (by decide)
    (edge h only mq q2 ordinary res)
    (edge h only m5 (by decide) (by decide : ¬ exceptional 5) (by decide))
  exact (by decide : ¬ exceptional 3) (only 3 Nat.prime_three (by decide) sqr)

-- From the corresponding modulus-three lemma of the registered ancestor.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

-- From the corresponding modulus-three lemma of the registered ancestor.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- A binary source congruent to two modulo three would supply a second three. -/
theorem no_seed_two_mod_three {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r=23 ∨ r=41 ∨ r=53 ∨ r=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5)
    (ordinary : ¬ (q=23 ∨ q=41 ∨ q=53 ∨ q=97)) (res : 3 ∣ q+1)
    (seed : q ∣ 2^(2*d)+1) : False :=
  excludes_of_seed h only hb om pq q2 q5 ordinary res seed hd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem composite_seed {n m d F : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hF : F ∣ 2^(2*d)+1) (res : F % 3 = 2)
    (cop : Nat.Coprime F (2*5*23*41*53*97)) : ¬ d ∣ m := by
  obtain ⟨q, pq, qF, q3⟩ := o25_exists_prime_two_mod_three res
  have avoid : ¬ q ∣ 2*5*23*41*53*97 := by
    intro hd
    have hg := Nat.dvd_gcd qF hd
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at hg
    exact pq.ne_one (Nat.dvd_one.mp hg)
  have q2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have q5 : q ≠ 5 := by rintro rfl; exact avoid (by decide)
  have ordinary : ¬ exceptional q := by
    rintro (rfl | rfl | rfl | rfl) <;> exact avoid (by decide)
  exact excludes_of_seed h only hb om pq q2 q5 ordinary (by omega) (qF.trans hF)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem mem_two {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) : 2 ∈ n.primeFactors := by
  have pos : 0 < m := by obtain ⟨v, eq⟩ := om; omega
  exact mem_pf h.2.ne' Nat.prime_two
    ((Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem binary_part {n m d : ℕ} (hb : n.factorization 2 = 2*m)
    (om : Odd m) (dm : d ∣ m) : 2^(2*d)+1 ∣ C n 2 := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have hf : n.factorization 2 = (2*d)*u := by rw [hb, eq, Nat.mul_assoc]
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  simpa only [C, Nat.add_comm 1] using lift

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem child {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2)
    (ordinary : ¬ exceptional q) (pr : r.Prime) (r2 : r ≠ 2) (hr : r ∣ q+1) :
    r ∈ n.primeFactors := by
  exact mem_pf h.2.ne' pr (odd_dvd ((Nat.coprime_primes pr Nat.prime_two).mpr r2)
    ((edge h only qm q2 ordinary hr).trans (single_dvd h qm)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem no_second_five {n m q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (ordinary : ¬ exceptional q)
    (hr : 5 ∣ q+1) : False := by
  have tb : 5 ∣ C n 2 :=
    (show 5 ∣ 2^(2*1)+1 by decide).trans (binary_part hb om (one_dvd m))
  have sqr := collide h qm (mem_two h hb om) q2 (by decide : Nat.Prime 5) (by decide)
    (edge h only qm q2 ordinary hr) tb
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem no_five {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (hd : 5 ∣ m) : False := by
  have tb : 5^2 ∣ C n 2 :=
    (show 5^2 ∣ 2^(2*5)+1 by decide).trans (binary_part hb om hd)
  have sqr : 5^2 ∣ n := odd_dvd (by decide : Nat.Coprime (5^2) 2)
    (tb.trans (single_dvd h (mem_two h hb om)))
  exact (by decide : ¬ exceptional 5) (only 5 (by decide) (by decide) sqr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private def witness : ℕ → ℕ
  | 7 => 29
  | 13 => 1613
  | 17 => 137
  | 23 => 1013
  | 29 => 536903681
  | 31 => 8681
  | 37 => 149
  | 41 => 10169
  | 43 => 173
  | 47 => 3761
  | 53 => 586477649
  | 59 => 1181
  | 61 => 1709
  | 67 => 269
  | 71 => 569
  | 73 => 293
  | 79 => 317
  | 97 => 389
  | 101 => 809
  | 103 => 41201
  | 107 => 857
  | 109 => 5669
  | 127 => 509
  | _ => 1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem witness_checked : ∀ i : Fin 128, i.val.Prime → i.val ≠ 2 → i.val ≠ 3 → i.val ≠ 5 → i.val ≠ 11 → i.val ≠ 19 → i.val ≠ 83 → i.val ≠ 89 → i.val ≠ 113 →
    (witness i.val ∣ 2^(2*i.val)+1) ∧ witness i.val % 3 = 2 ∧
      Nat.Coprime (witness i.val) (2*5*23*41*53*97) := by
  intro i hp h2 h3 h5 h11 h19 h83 h89 h113
  have table : (List.range 128).all (fun x =>
      decide (x.minFac ≠ x) || ([0,1,2,3,5,11,19,83,89,113] : List ℕ).contains x ||
      decide (witness x ∣ 2^(2*x)+1 ∧ witness x % 3 = 2 ∧ Nat.Coprime (witness x) (2*5*23*41*53*97))) = true := by
    decide +kernel
  have ok := List.all_eq_true.mp table i.val (List.mem_range.mpr i.isLt)
  simp only [Bool.or_eq_true_iff, decide_eq_true_eq, List.contains_iff_mem, or_assoc] at ok
  rcases ok with composite | special | result
  · exact (composite hp.minFac_eq).elim
  · have lb := hp.two_le
    simp only [List.mem_cons, List.not_mem_nil, or_false] at special
    omega
  · exact result


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exclude11 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 11 ∣ m) : False := by
  have root : 397 ∈ n.primeFactors := source (d := 11) (q := 397) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 199 ∈ n.primeFactors := child (q := 397) (r := 199) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exclude19 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 19 ∣ m) : False := by
  have root : 229 ∈ n.primeFactors := source (d := 19) (q := 229) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exclude83 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 83 ∣ m) : False := by
  have root : 997 ∈ n.primeFactors := source (d := 83) (q := 997) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  have leaf : 499 ∈ n.primeFactors := child (q := 997) (r := 499) h only root (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_second_five h only hb om leaf (by decide) (by decide) (by decide)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exclude89 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 89 ∣ m) : False := by
  have root : 1069 ∈ n.primeFactors := source (d := 89) (q := 1069) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem exclude113 {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m) (hd : 113 ∣ m) : False := by
  have root : 58309 ∈ n.primeFactors := source (d := 113) (q := 58309) h hb om hd (by norm_num) (by decide) (by decide +kernel)
  exact no_second_five h only hb om root (by decide) (by decide) (by decide)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- Under four-prime repeated support, three is the only possible prime divisor
of the odd binary half-exponent through 127. -/
theorem small_prime_eq_three {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : r.Prime) (hd : r ∣ m)
    (hle : r ≤ 127) : r = 3 := by
  by_cases h2 : r = 2
  · subst r
    obtain ⟨v, hv⟩ := om
    omega
  by_cases h3 : r = 3
  · exact h3
  by_cases h5 : r = 5
  · subst r
    exact (no_five h only hb om hd).elim
  by_cases h11 : r = 11
  · subst r
    exact (exclude11 h only hb om hd).elim
  by_cases h19 : r = 19
  · subst r
    exact (exclude19 h only hb om hd).elim
  by_cases h83 : r = 83
  · subst r
    exact (exclude83 h only hb om hd).elim
  by_cases h89 : r = 89
  · subst r
    exact (exclude89 h only hb om hd).elim
  by_cases h113 : r = 113
  · subst r
    exact (exclude113 h only hb om hd).elim
  obtain ⟨dvd, res, cop⟩ := witness_checked ⟨r, by omega⟩ hp h2 h3 h5 h11 h19 h83 h89 h113
  exact (composite_seed (d := r) (F := witness r) h only hb om dvd res cop hd).elim


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem no_bad_prime_le127 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (hle : p ≤ 127) (bad : p%8 = 5 ∨ p%8 = 7) : False := by
  have eq := small_prime_eq_three h only hb om hp hd hle
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- A prime factor of the cofactor remaining after either residual prime
is removed exceeds 127, without requiring that the repeated odd prime be unique. -/
theorem cofactor_prime_gt_127 {n m p k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q=23 ∨ q=41 ∨ q=53 ∨ q=97)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) (hr : r.Prime) (hd : r ∣ k) : 127 < r := by
  by_contra! le
  have drm : r ∣ m := by rw [hm]; exact hd.trans (dvd_mul_left k p)
  have eq := small_prime_eq_three h only hb om hr drm le
  subst r
  obtain ⟨a, ha⟩ := hd
  rcases hp with rfl | rfl
  · apply BinaryResidualTripleExclusions.excludes_7971_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩
  · apply BinaryResidualTripleExclusions.excludes_11283_of_support (S := exceptional) h only hb om (by decide)
    exact ⟨a, by rw [hm, ha]; omega⟩

end BinarySmallResidues

/-
Every divisor of the odd binary half-exponent is 1 or 3 modulo 8 when all
repeated odd primes lie in {23, 41, 53, 97}. The public Aurifeuillean prime
witness is due to @PiggeryStudio. The exact order bound is the one in the
canonical reduction of the fixed-large-prime binary exponent problem.
-/

namespace BinaryDivisorResidues

open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.EventAurif
  (aurif_prime)
open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3
  (four_mul_prime_dvd_pred)

/-- Bad prime indices generate an ordinary prime greater than every exception. -/
private theorem no_bad_large_prime {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (large : 127 < p) (bad : p % 8 = 5 ∨ p % 8 = 7) : False := by
  obtain ⟨q, hq, q5, q3, seed⟩ := aurif_prime p bad
  have seed4 : q ∣ 4 ^ p + 1 := by
    simpa only [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] using seed
  have order := four_mul_prime_dvd_pred hp (by omega) hq q5 seed4
  have qpos := hq.two_le
  have lower : 4 * p ≤ q - 1 := Nat.le_of_dvd (by omega) order
  have ordinary : ¬ (q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97) := by omega
  exact BinarySmallResidues.no_seed_two_mod_three h only hb om hd hq (by omega) q5
    ordinary (by omega) seed

theorem prime_residue {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  obtain ⟨u, huv⟩ := hd
  have oddp : Odd p := (Nat.odd_mul.mp (show Odd (p * u) by rwa [← huv])).1
  have parity := Nat.odd_iff.mp oddp
  by_contra hn
  have bad : p % 8 = 5 ∨ p % 8 = 7 := by omega
  by_cases small : p ≤ 127
  · exact BinarySmallResidues.no_bad_prime_le127 h only hb om hp ⟨u, huv⟩ small bad
  · exact no_bad_large_prime h only hb om hp ⟨u, huv⟩ (by omega) bad

private theorem product_residue (l : List ℕ)
    (good : ∀ p ∈ l, p % 8 = 1 ∨ p % 8 = 3) :
    l.prod % 8 = 1 ∨ l.prod % 8 = 3 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    have ha := good a List.mem_cons_self
    have hl := ih (fun p hp => good p (List.mem_cons_of_mem _ hp))
    rw [List.prod_cons, Nat.mul_mod]
    rcases ha with ha | ha <;> rcases hl with hl | hl <;> simp [ha, hl]

/-- The complete divisor restriction, including composite indices and multiplicity. -/
theorem divisor_residue {n m d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97)
    (hb : n.factorization 2 = 2 * m) (om : Odd m) (hd : d ∣ m) :
    d % 8 = 1 ∨ d % 8 = 3 := by
  have mpos : m ≠ 0 := by obtain ⟨u, hu⟩ := om; omega
  have dpos : d ≠ 0 := fun hz => mpos (zero_dvd_iff.mp (hz ▸ hd))
  have good : ∀ p ∈ d.primeFactorsList, p % 8 = 1 ∨ p % 8 = 3 := by
    intro p hp
    exact prime_residue h only hb om (Nat.prime_of_mem_primeFactorsList hp)
      ((Nat.dvd_of_mem_primeFactorsList hp).trans hd)
  simpa only [Nat.prod_primeFactorsList dpos] using product_residue d.primeFactorsList good

end BinaryDivisorResidues

namespace BinaryResidualCofactorGap

theorem cofactor_eq_one_or_ge_131 {k : ℕ} (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) : k = 1 ∨ 131 ≤ k := by
  by_cases unit : k = 1
  · exact Or.inl unit
  right
  let r := k.minFac
  have prime : r.Prime := Nat.minFac_prime unit
  have lower : 127 < r := large r prime (Nat.minFac_dvd k)
  have endpoint : 131 ≤ r := by
    by_contra! smaller
    have choices : r = 128 ∨ r = 129 ∨ r = 130 := by omega
    rcases choices with e | e | e <;> rw [e] at prime <;> norm_num at prime
  exact endpoint.trans (Nat.le_of_dvd hk (Nat.minFac_dvd k))

theorem binary_gap {a p k : ℕ} (ha : a = 2 * (p * k)) (hk : 0 < k)
    (large : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r) :
    a = 2 * p ∨ 2 * (p * 131) ≤ a := by
  rcases cofactor_eq_one_or_ge_131 hk large with e | h
  · left
    simpa [e] using ha
  · right
    rw [ha]
    exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left p h)

end BinaryResidualCofactorGap

namespace BinaryResidualCofactorGap

theorem residual_binary_gap {n m p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : p = 2657 ∨ p = 3761) (hm : m = p*k) :
    padicValNat 2 n = 2*p ∨ 2*(p*131) ≤ padicValNat 2 n := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have hk : 0 < k := by
    by_contra! hz
    have zero : k = 0 := by omega
    simp [zero] at hm
    obtain ⟨x, hx⟩ := om
    omega
  apply binary_gap (k := k) (by simpa [hm] using binary) hk
  intro r pr dv
  exact BinarySmallResidues.cofactor_prime_gt_127 h only hb om hp hm pr dv

end BinaryResidualCofactorGap


namespace BinaryLeastPrime53

open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev component (n q : ℕ) := 1 + q ^ n.factorization q

private theorem bin_edge {n p u r : ℕ} (factor : n.factorization 2 = (2*p)*u)
    (ou : Odd u) (hr : r ∣ 2^(2*p)+1) : r ∣ component n 2 := by
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*p)) 1 ou
  rw [one_pow, ← pow_mul, ← factor] at lift
  simpa only [component, Nat.add_comm 1] using hr.trans lift

/-- The four possible repeated odd primes in the finite-index reduction. -/
abbrev IsExceptional (q : ℕ) : Prop := q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97

private theorem ordinary_edge {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x) (qm : q ∈ n.primeFactors)
    (q2 : q ≠ 2) (ordinary : ¬ IsExceptional q) (divisor : r ∣ q+1) : r ∣ component n q := by
  have hq := Nat.prime_of_mem_primeFactors qm
  have positive := (hq.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors qm)
  have one : n.factorization q = 1 := by
    by_contra ne
    exact ordinary (uniq q hq q2 ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))
  simpa only [component, one, pow_one, Nat.add_comm 1] using divisor

private theorem successor {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2) (edge : r ∣ component n q) :
    r ∈ n.primeFactors :=
  mem_pf h.2.ne' rp (odd_dvd ((Nat.coprime_primes rp Nat.prime_two).mpr r2)
    (edge.trans (single_dvd h qm)))

private theorem no_square {n r : ℕ}
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (rp : r.Prime) (r2 : r ≠ 2) (ordinary : ¬ IsExceptional r) (sq : r^2 ∣ 2*n) : False :=
  ordinary (uniq r rp r2 (odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) sq))

private theorem double_edge {n q z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (zm : z ∈ n.primeFactors) (dif : q ≠ z)
    (left : r ∣ component n q) (right : r ∣ component n z) : r^2 ∣ 2*n := by
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm zm dif)



set_option maxRecDepth 20000 in
private theorem lucas_1009 : Nat.Prime 1009 :=
  Repeated53Levels.prime_of_lucas 1009 11 3 [(2, 4), (3, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1033 : Nat.Prime 1033 :=
  Repeated53Levels.prime_of_lucas 1033 5 3 [(2, 3), (3, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1049 : Nat.Prime 1049 :=
  Repeated53Levels.prime_of_lucas 1049 3 3 [(2, 3), (131, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 131))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1063 : Nat.Prime 1063 :=
  Repeated53Levels.prime_of_lucas 1063 3 3 [(2, 1), (3, 2), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1069 : Nat.Prime 1069 :=
  Repeated53Levels.prime_of_lucas 1069 6 3 [(2, 2), (3, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1097 : Nat.Prime 1097 :=
  Repeated53Levels.prime_of_lucas 1097 3 3 [(2, 3), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1129 : Nat.Prime 1129 :=
  Repeated53Levels.prime_of_lucas 1129 11 3 [(2, 3), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1151 : Nat.Prime 1151 :=
  Repeated53Levels.prime_of_lucas 1151 17 3 [(2, 1), (5, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1153 : Nat.Prime 1153 :=
  Repeated53Levels.prime_of_lucas 1153 5 3 [(2, 7), (3, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1193 : Nat.Prime 1193 :=
  Repeated53Levels.prime_of_lucas 1193 3 3 [(2, 3), (149, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 149))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1201 : Nat.Prime 1201 :=
  Repeated53Levels.prime_of_lucas 1201 11 3 [(2, 4), (3, 1), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1217 : Nat.Prime 1217 :=
  Repeated53Levels.prime_of_lucas 1217 3 3 [(2, 6), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1249 : Nat.Prime 1249 :=
  Repeated53Levels.prime_of_lucas 1249 7 3 [(2, 5), (3, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1259 : Nat.Prime 1259 :=
  Repeated53Levels.prime_of_lucas 1259 2 3 [(2, 1), (17, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1289 : Nat.Prime 1289 :=
  Repeated53Levels.prime_of_lucas 1289 6 3 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1297 : Nat.Prime 1297 :=
  Repeated53Levels.prime_of_lucas 1297 10 3 [(2, 4), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1321 : Nat.Prime 1321 :=
  Repeated53Levels.prime_of_lucas 1321 13 3 [(2, 3), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1361 : Nat.Prime 1361 :=
  Repeated53Levels.prime_of_lucas 1361 3 3 [(2, 4), (5, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1409 : Nat.Prime 1409 :=
  Repeated53Levels.prime_of_lucas 1409 3 3 [(2, 7), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1433 : Nat.Prime 1433 :=
  Repeated53Levels.prime_of_lucas 1433 3 3 [(2, 3), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1451 : Nat.Prime 1451 :=
  Repeated53Levels.prime_of_lucas 1451 2 3 [(2, 1), (5, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1481 : Nat.Prime 1481 :=
  Repeated53Levels.prime_of_lucas 1481 3 3 [(2, 3), (5, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1489 : Nat.Prime 1489 :=
  Repeated53Levels.prime_of_lucas 1489 14 3 [(2, 4), (3, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1511 : Nat.Prime 1511 :=
  Repeated53Levels.prime_of_lucas 1511 11 3 [(2, 1), (5, 1), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 151))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1553 : Nat.Prime 1553 :=
  Repeated53Levels.prime_of_lucas 1553 3 3 [(2, 4), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1601 : Nat.Prime 1601 :=
  Repeated53Levels.prime_of_lucas 1601 3 3 [(2, 6), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1609 : Nat.Prime 1609 :=
  Repeated53Levels.prime_of_lucas 1609 7 3 [(2, 3), (3, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1637 : Nat.Prime 1637 :=
  Repeated53Levels.prime_of_lucas 1637 2 3 [(2, 2), (409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 409))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1657 : Nat.Prime 1657 :=
  Repeated53Levels.prime_of_lucas 1657 11 3 [(2, 3), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1697 : Nat.Prime 1697 :=
  Repeated53Levels.prime_of_lucas 1697 3 3 [(2, 5), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1721 : Nat.Prime 1721 :=
  Repeated53Levels.prime_of_lucas 1721 3 3 [(2, 3), (5, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1733 : Nat.Prime 1733 :=
  Repeated53Levels.prime_of_lucas 1733 2 3 [(2, 2), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 433))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1753 : Nat.Prime 1753 :=
  Repeated53Levels.prime_of_lucas 1753 7 3 [(2, 3), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1777 : Nat.Prime 1777 :=
  Repeated53Levels.prime_of_lucas 1777 5 3 [(2, 4), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1801 : Nat.Prime 1801 :=
  Repeated53Levels.prime_of_lucas 1801 11 3 [(2, 3), (3, 2), (5, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1873 : Nat.Prime 1873 :=
  Repeated53Levels.prime_of_lucas 1873 10 3 [(2, 4), (3, 2), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1889 : Nat.Prime 1889 :=
  Repeated53Levels.prime_of_lucas 1889 3 3 [(2, 5), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1913 : Nat.Prime 1913 :=
  Repeated53Levels.prime_of_lucas 1913 3 3 [(2, 3), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1931 : Nat.Prime 1931 :=
  Repeated53Levels.prime_of_lucas 1931 2 3 [(2, 1), (5, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1993 : Nat.Prime 1993 :=
  Repeated53Levels.prime_of_lucas 1993 5 3 [(2, 3), (3, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2017 : Nat.Prime 2017 :=
  Repeated53Levels.prime_of_lucas 2017 5 3 [(2, 5), (3, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2069 : Nat.Prime 2069 :=
  Repeated53Levels.prime_of_lucas 2069 2 3 [(2, 2), (11, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2081 : Nat.Prime 2081 :=
  Repeated53Levels.prime_of_lucas 2081 3 3 [(2, 5), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2089 : Nat.Prime 2089 :=
  Repeated53Levels.prime_of_lucas 2089 7 3 [(2, 3), (3, 2), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2113 : Nat.Prime 2113 :=
  Repeated53Levels.prime_of_lucas 2113 5 3 [(2, 6), (3, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2129 : Nat.Prime 2129 :=
  Repeated53Levels.prime_of_lucas 2129 3 3 [(2, 4), (7, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2137 : Nat.Prime 2137 :=
  Repeated53Levels.prime_of_lucas 2137 10 3 [(2, 3), (3, 1), (89, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 89))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2153 : Nat.Prime 2153 :=
  Repeated53Levels.prime_of_lucas 2153 3 3 [(2, 3), (269, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 269))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2161 : Nat.Prime 2161 :=
  Repeated53Levels.prime_of_lucas 2161 23 3 [(2, 4), (3, 3), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2267 : Nat.Prime 2267 :=
  Repeated53Levels.prime_of_lucas 2267 2 3 [(2, 1), (11, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2273 : Nat.Prime 2273 :=
  Repeated53Levels.prime_of_lucas 2273 3 3 [(2, 5), (71, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2281 : Nat.Prime 2281 :=
  Repeated53Levels.prime_of_lucas 2281 7 3 [(2, 3), (3, 1), (5, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2297 : Nat.Prime 2297 :=
  Repeated53Levels.prime_of_lucas 2297 5 3 [(2, 3), (7, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2309 : Nat.Prime 2309 :=
  Repeated53Levels.prime_of_lucas 2309 2 3 [(2, 2), (577, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 577))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2377 : Nat.Prime 2377 :=
  Repeated53Levels.prime_of_lucas 2377 5 3 [(2, 3), (3, 3), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2393 : Nat.Prime 2393 :=
  Repeated53Levels.prime_of_lucas 2393 3 3 [(2, 3), (13, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2417 : Nat.Prime 2417 :=
  Repeated53Levels.prime_of_lucas 2417 3 3 [(2, 4), (151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 151))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2441 : Nat.Prime 2441 :=
  Repeated53Levels.prime_of_lucas 2441 6 3 [(2, 3), (5, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2473 : Nat.Prime 2473 :=
  Repeated53Levels.prime_of_lucas 2473 5 3 [(2, 3), (3, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2521 : Nat.Prime 2521 :=
  Repeated53Levels.prime_of_lucas 2521 17 3 [(2, 3), (3, 2), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2593 : Nat.Prime 2593 :=
  Repeated53Levels.prime_of_lucas 2593 7 3 [(2, 5), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2609 : Nat.Prime 2609 :=
  Repeated53Levels.prime_of_lucas 2609 3 3 [(2, 4), (163, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 163))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2617 : Nat.Prime 2617 :=
  Repeated53Levels.prime_of_lucas 2617 5 3 [(2, 3), (3, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2633 : Nat.Prime 2633 :=
  Repeated53Levels.prime_of_lucas 2633 3 3 [(2, 3), (7, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2677 : Nat.Prime 2677 :=
  Repeated53Levels.prime_of_lucas 2677 2 3 [(2, 2), (3, 1), (223, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 223))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2689 : Nat.Prime 2689 :=
  Repeated53Levels.prime_of_lucas 2689 19 3 [(2, 7), (3, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2693 : Nat.Prime 2693 :=
  Repeated53Levels.prime_of_lucas 2693 2 3 [(2, 2), (673, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 673))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2713 : Nat.Prime 2713 :=
  Repeated53Levels.prime_of_lucas 2713 5 3 [(2, 3), (3, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2729 : Nat.Prime 2729 :=
  Repeated53Levels.prime_of_lucas 2729 3 3 [(2, 3), (11, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2753 : Nat.Prime 2753 :=
  Repeated53Levels.prime_of_lucas 2753 3 3 [(2, 6), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2777 : Nat.Prime 2777 :=
  Repeated53Levels.prime_of_lucas 2777 3 3 [(2, 3), (347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 347))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2801 : Nat.Prime 2801 :=
  Repeated53Levels.prime_of_lucas 2801 3 3 [(2, 4), (5, 2), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2833 : Nat.Prime 2833 :=
  Repeated53Levels.prime_of_lucas 2833 5 3 [(2, 4), (3, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2857 : Nat.Prime 2857 :=
  Repeated53Levels.prime_of_lucas 2857 11 3 [(2, 3), (3, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2887 : Nat.Prime 2887 :=
  Repeated53Levels.prime_of_lucas 2887 5 3 [(2, 1), (3, 1), (13, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2897 : Nat.Prime 2897 :=
  Repeated53Levels.prime_of_lucas 2897 3 3 [(2, 4), (181, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 181))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2903 : Nat.Prime 2903 :=
  Repeated53Levels.prime_of_lucas 2903 5 3 [(2, 1), (1451, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1451)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2953 : Nat.Prime 2953 :=
  Repeated53Levels.prime_of_lucas 2953 13 3 [(2, 3), (3, 2), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2969 : Nat.Prime 2969 :=
  Repeated53Levels.prime_of_lucas 2969 3 3 [(2, 3), (7, 1), (53, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 53))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3001 : Nat.Prime 3001 :=
  Repeated53Levels.prime_of_lucas 3001 14 3 [(2, 3), (3, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3041 : Nat.Prime 3041 :=
  Repeated53Levels.prime_of_lucas 3041 3 3 [(2, 5), (5, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3049 : Nat.Prime 3049 :=
  Repeated53Levels.prime_of_lucas 3049 11 3 [(2, 3), (3, 1), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3089 : Nat.Prime 3089 :=
  Repeated53Levels.prime_of_lucas 3089 3 3 [(2, 4), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3121 : Nat.Prime 3121 :=
  Repeated53Levels.prime_of_lucas 3121 7 3 [(2, 4), (3, 1), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3137 : Nat.Prime 3137 :=
  Repeated53Levels.prime_of_lucas 3137 3 3 [(2, 6), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3169 : Nat.Prime 3169 :=
  Repeated53Levels.prime_of_lucas 3169 7 3 [(2, 5), (3, 2), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3209 : Nat.Prime 3209 :=
  Repeated53Levels.prime_of_lucas 3209 3 3 [(2, 3), (401, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 401))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3217 : Nat.Prime 3217 :=
  Repeated53Levels.prime_of_lucas 3217 5 3 [(2, 4), (3, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3257 : Nat.Prime 3257 :=
  Repeated53Levels.prime_of_lucas 3257 3 3 [(2, 3), (11, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3313 : Nat.Prime 3313 :=
  Repeated53Levels.prime_of_lucas 3313 10 3 [(2, 4), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3329 : Nat.Prime 3329 :=
  Repeated53Levels.prime_of_lucas 3329 3 3 [(2, 8), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3347 : Nat.Prime 3347 :=
  Repeated53Levels.prime_of_lucas 3347 2 3 [(2, 1), (7, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 239))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3361 : Nat.Prime 3361 :=
  Repeated53Levels.prime_of_lucas 3361 22 3 [(2, 5), (3, 1), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3373 : Nat.Prime 3373 :=
  Repeated53Levels.prime_of_lucas 3373 5 3 [(2, 2), (3, 1), (281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 281))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3433 : Nat.Prime 3433 :=
  Repeated53Levels.prime_of_lucas 3433 5 3 [(2, 3), (3, 1), (11, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3449 : Nat.Prime 3449 :=
  Repeated53Levels.prime_of_lucas 3449 3 3 [(2, 3), (431, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 431))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3457 : Nat.Prime 3457 :=
  Repeated53Levels.prime_of_lucas 3457 7 3 [(2, 7), (3, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3529 : Nat.Prime 3529 :=
  Repeated53Levels.prime_of_lucas 3529 17 3 [(2, 3), (3, 2), (7, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3593 : Nat.Prime 3593 :=
  Repeated53Levels.prime_of_lucas 3593 3 3 [(2, 3), (449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 449))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3607 : Nat.Prime 3607 :=
  Repeated53Levels.prime_of_lucas 3607 5 3 [(2, 1), (3, 1), (601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 601))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3617 : Nat.Prime 3617 :=
  Repeated53Levels.prime_of_lucas 3617 3 3 [(2, 5), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3673 : Nat.Prime 3673 :=
  Repeated53Levels.prime_of_lucas 3673 5 3 [(2, 3), (3, 3), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3697 : Nat.Prime 3697 :=
  Repeated53Levels.prime_of_lucas 3697 5 3 [(2, 4), (3, 1), (7, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3769 : Nat.Prime 3769 :=
  Repeated53Levels.prime_of_lucas 3769 7 3 [(2, 3), (3, 1), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 157))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3793 : Nat.Prime 3793 :=
  Repeated53Levels.prime_of_lucas 3793 5 3 [(2, 4), (3, 1), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3833 : Nat.Prime 3833 :=
  Repeated53Levels.prime_of_lucas 3833 3 3 [(2, 3), (479, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 479))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3881 : Nat.Prime 3881 :=
  Repeated53Levels.prime_of_lucas 3881 13 3 [(2, 3), (5, 1), (97, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 97))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3889 : Nat.Prime 3889 :=
  Repeated53Levels.prime_of_lucas 3889 11 3 [(2, 4), (3, 5)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3929 : Nat.Prime 3929 :=
  Repeated53Levels.prime_of_lucas 3929 3 3 [(2, 3), (491, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 491))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4001 : Nat.Prime 4001 :=
  Repeated53Levels.prime_of_lucas 4001 3 3 [(2, 5), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4049 : Nat.Prime 4049 :=
  Repeated53Levels.prime_of_lucas 4049 3 3 [(2, 4), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4057 : Nat.Prime 4057 :=
  Repeated53Levels.prime_of_lucas 4057 5 3 [(2, 3), (3, 1), (13, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4073 : Nat.Prime 4073 :=
  Repeated53Levels.prime_of_lucas 4073 3 3 [(2, 3), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 509))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4133 : Nat.Prime 4133 :=
  Repeated53Levels.prime_of_lucas 4133 2 4 [(2, 2), (1033, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1033)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4139 : Nat.Prime 4139 :=
  Repeated53Levels.prime_of_lucas 4139 2 4 [(2, 1), (2069, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2069)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4481 : Nat.Prime 4481 :=
  Repeated53Levels.prime_of_lucas 4481 3 4 [(2, 7), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4517 : Nat.Prime 4517 :=
  Repeated53Levels.prime_of_lucas 4517 2 4 [(2, 2), (1129, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1129)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4567 : Nat.Prime 4567 :=
  Repeated53Levels.prime_of_lucas 4567 3 4 [(2, 1), (3, 1), (761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 761))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_5189 : Nat.Prime 5189 :=
  Repeated53Levels.prime_of_lucas 5189 2 4 [(2, 2), (1297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1297)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_5393 : Nat.Prime 5393 :=
  Repeated53Levels.prime_of_lucas 5393 3 4 [(2, 4), (337, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 337))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_5653 : Nat.Prime 5653 :=
  Repeated53Levels.prime_of_lucas 5653 5 4 [(2, 2), (3, 2), (157, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 157))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_5807 : Nat.Prime 5807 :=
  Repeated53Levels.prime_of_lucas 5807 5 4 [(2, 1), (2903, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2903)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_6473 : Nat.Prime 6473 :=
  Repeated53Levels.prime_of_lucas 6473 3 4 [(2, 3), (809, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 809))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_6607 : Nat.Prime 6607 :=
  Repeated53Levels.prime_of_lucas 6607 3 4 [(2, 1), (3, 2), (367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 367))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_7013 : Nat.Prime 7013 :=
  Repeated53Levels.prime_of_lucas 7013 2 4 [(2, 2), (1753, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1753)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_7109 : Nat.Prime 7109 :=
  Repeated53Levels.prime_of_lucas 7109 2 4 [(2, 2), (1777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1777)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_7213 : Nat.Prime 7213 :=
  Repeated53Levels.prime_of_lucas 7213 5 4 [(2, 2), (3, 1), (601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 601))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_7433 : Nat.Prime 7433 :=
  Repeated53Levels.prime_of_lucas 7433 3 4 [(2, 3), (929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 929))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_8069 : Nat.Prime 8069 :=
  Repeated53Levels.prime_of_lucas 8069 2 4 [(2, 2), (2017, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2017)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_8179 : Nat.Prime 8179 :=
  Repeated53Levels.prime_of_lucas 8179 2 4 [(2, 1), (3, 1), (29, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_9133 : Nat.Prime 9133 :=
  Repeated53Levels.prime_of_lucas 9133 6 4 [(2, 2), (3, 1), (761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 761))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_10169 : Nat.Prime 10169 :=
  Repeated53Levels.prime_of_lucas 10169 3 4 [(2, 3), (31, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_10313 : Nat.Prime 10313 :=
  Repeated53Levels.prime_of_lucas 10313 3 4 [(2, 3), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1289)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_10853 : Nat.Prime 10853 :=
  Repeated53Levels.prime_of_lucas 10853 2 4 [(2, 2), (2713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2713)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_11161 : Nat.Prime 11161 :=
  Repeated53Levels.prime_of_lucas 11161 7 4 [(2, 3), (3, 2), (5, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_11273 : Nat.Prime 11273 :=
  Repeated53Levels.prime_of_lucas 11273 3 4 [(2, 3), (1409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1409)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_11549 : Nat.Prime 11549 :=
  Repeated53Levels.prime_of_lucas 11549 2 4 [(2, 2), (2887, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2887)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_11813 : Nat.Prime 11813 :=
  Repeated53Levels.prime_of_lucas 11813 2 4 [(2, 2), (2953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2953)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_12109 : Nat.Prime 12109 :=
  Repeated53Levels.prime_of_lucas 12109 6 4 [(2, 2), (3, 1), (1009, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1009)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_12197 : Nat.Prime 12197 :=
  Repeated53Levels.prime_of_lucas 12197 2 4 [(2, 2), (3049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3049)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_12809 : Nat.Prime 12809 :=
  Repeated53Levels.prime_of_lucas 12809 3 4 [(2, 3), (1601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1601)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_13577 : Nat.Prime 13577 :=
  Repeated53Levels.prime_of_lucas 13577 3 4 [(2, 3), (1697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1697)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_13829 : Nat.Prime 13829 :=
  Repeated53Levels.prime_of_lucas 13829 2 4 [(2, 2), (3457, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3457)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_14369 : Nat.Prime 14369 :=
  Repeated53Levels.prime_of_lucas 14369 3 4 [(2, 5), (449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 449))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_15077 : Nat.Prime 15077 :=
  Repeated53Levels.prime_of_lucas 15077 2 4 [(2, 2), (3769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3769)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_15091 : Nat.Prime 15091 :=
  Repeated53Levels.prime_of_lucas 15091 2 4 [(2, 1), (3, 1), (5, 1), (503, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 503))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_15173 : Nat.Prime 15173 :=
  Repeated53Levels.prime_of_lucas 15173 2 4 [(2, 2), (3793, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3793)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_16063 : Nat.Prime 16063 :=
  Repeated53Levels.prime_of_lucas 16063 5 4 [(2, 1), (3, 1), (2677, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_2677)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_16229 : Nat.Prime 16229 :=
  Repeated53Levels.prime_of_lucas 16229 2 4 [(2, 2), (4057, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_4057)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_16673 : Nat.Prime 16673 :=
  Repeated53Levels.prime_of_lucas 16673 3 4 [(2, 5), (521, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 521))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_18149 : Nat.Prime 18149 :=
  Repeated53Levels.prime_of_lucas 18149 2 4 [(2, 2), (13, 1), (349, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 349))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_19211 : Nat.Prime 19211 :=
  Repeated53Levels.prime_of_lucas 19211 6 4 [(2, 1), (5, 1), (17, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_19309 : Nat.Prime 19309 :=
  Repeated53Levels.prime_of_lucas 19309 6 4 [(2, 2), (3, 1), (1609, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1609)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_22409 : Nat.Prime 22409 :=
  Repeated53Levels.prime_of_lucas 22409 3 4 [(2, 3), (2801, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2801)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_22669 : Nat.Prime 22669 :=
  Repeated53Levels.prime_of_lucas 22669 2 4 [(2, 2), (3, 1), (1889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1889)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23099 : Nat.Prime 23099 :=
  Repeated53Levels.prime_of_lucas 23099 2 4 [(2, 1), (11549, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_11549)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23173 : Nat.Prime 23173 :=
  Repeated53Levels.prime_of_lucas 23173 5 4 [(2, 2), (3, 1), (1931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1931)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23633 : Nat.Prime 23633 :=
  Repeated53Levels.prime_of_lucas 23633 5 4 [(2, 4), (7, 1), (211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 211))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23753 : Nat.Prime 23753 :=
  Repeated53Levels.prime_of_lucas 23753 3 4 [(2, 3), (2969, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2969)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23899 : Nat.Prime 23899 :=
  Repeated53Levels.prime_of_lucas 23899 2 4 [(2, 1), (3, 1), (7, 1), (569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 569))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_25097 : Nat.Prime 25097 :=
  Repeated53Levels.prime_of_lucas 25097 3 4 [(2, 3), (3137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3137)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_26513 : Nat.Prime 26513 :=
  Repeated53Levels.prime_of_lucas 26513 3 4 [(2, 4), (1657, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1657)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_27277 : Nat.Prime 27277 :=
  Repeated53Levels.prime_of_lucas 27277 6 4 [(2, 2), (3, 1), (2273, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_2273)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_29209 : Nat.Prime 29209 :=
  Repeated53Levels.prime_of_lucas 29209 7 4 [(2, 3), (3, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1217)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_30757 : Nat.Prime 30757 :=
  Repeated53Levels.prime_of_lucas 30757 5 4 [(2, 2), (3, 1), (11, 1), (233, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 233))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_36389 : Nat.Prime 36389 :=
  Repeated53Levels.prime_of_lucas 36389 3 4 [(2, 2), (11, 1), (827, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 827))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_41389 : Nat.Prime 41389 :=
  Repeated53Levels.prime_of_lucas 41389 6 4 [(2, 2), (3, 1), (3449, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_3449)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_41621 : Nat.Prime 41621 :=
  Repeated53Levels.prime_of_lucas 41621 3 4 [(2, 2), (5, 1), (2081, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2081)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_42349 : Nat.Prime 42349 :=
  Repeated53Levels.prime_of_lucas 42349 2 4 [(2, 2), (3, 1), (3529, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_3529)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_42569 : Nat.Prime 42569 :=
  Repeated53Levels.prime_of_lucas 42569 3 4 [(2, 3), (17, 1), (313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 313))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_44497 : Nat.Prime 44497 :=
  Repeated53Levels.prime_of_lucas 44497 5 4 [(2, 4), (3, 3), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_44953 : Nat.Prime 44953 :=
  Repeated53Levels.prime_of_lucas 44953 5 4 [(2, 3), (3, 1), (1873, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1873)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_45329 : Nat.Prime 45329 :=
  Repeated53Levels.prime_of_lucas 45329 3 4 [(2, 4), (2833, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_2833)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_45337 : Nat.Prime 45337 :=
  Repeated53Levels.prime_of_lucas 45337 5 4 [(2, 3), (3, 1), (1889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1889)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_47797 : Nat.Prime 47797 :=
  Repeated53Levels.prime_of_lucas 47797 5 4 [(2, 2), (3, 1), (7, 1), (569, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 569))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_48017 : Nat.Prime 48017 :=
  Repeated53Levels.prime_of_lucas 48017 3 4 [(2, 4), (3001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3001)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_48341 : Nat.Prime 48341 :=
  Repeated53Levels.prime_of_lucas 48341 3 4 [(2, 2), (5, 1), (2417, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2417)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_48589 : Nat.Prime 48589 :=
  Repeated53Levels.prime_of_lucas 48589 10 4 [(2, 2), (3, 1), (4049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_4049)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_51673 : Nat.Prime 51673 :=
  Repeated53Levels.prime_of_lucas 51673 7 4 [(2, 3), (3, 1), (2153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_2153)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_52181 : Nat.Prime 52181 :=
  Repeated53Levels.prime_of_lucas 52181 3 4 [(2, 2), (5, 1), (2609, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2609)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_54581 : Nat.Prime 54581 :=
  Repeated53Levels.prime_of_lucas 54581 10 4 [(2, 2), (5, 1), (2729, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2729)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_56531 : Nat.Prime 56531 :=
  Repeated53Levels.prime_of_lucas 56531 2 4 [(2, 1), (5, 1), (5653, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_5653)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_58309 : Nat.Prime 58309 :=
  Repeated53Levels.prime_of_lucas 58309 6 4 [(2, 2), (3, 1), (43, 1), (113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 113))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_58417 : Nat.Prime 58417 :=
  Repeated53Levels.prime_of_lucas 58417 5 4 [(2, 4), (3, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1217)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_59561 : Nat.Prime 59561 :=
  Repeated53Levels.prime_of_lucas 59561 3 4 [(2, 3), (5, 1), (1489, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_1489)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_66071 : Nat.Prime 66071 :=
  Repeated53Levels.prime_of_lucas 66071 22 5 [(2, 1), (5, 1), (6607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_6607)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_71293 : Nat.Prime 71293 :=
  Repeated53Levels.prime_of_lucas 71293 5 5 [(2, 2), (3, 1), (13, 1), (457, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 457))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_71861 : Nat.Prime 71861 :=
  Repeated53Levels.prime_of_lucas 71861 7 5 [(2, 2), (5, 1), (3593, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_3593)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_73277 : Nat.Prime 73277 :=
  Repeated53Levels.prime_of_lucas 73277 3 5 [(2, 2), (7, 1), (2617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact lucas_2617)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_76099 : Nat.Prime 76099 :=
  Repeated53Levels.prime_of_lucas 76099 7 5 [(2, 1), (3, 1), (11, 1), (1153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact lucas_1153)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_77017 : Nat.Prime 77017 :=
  Repeated53Levels.prime_of_lucas 77017 7 5 [(2, 3), (3, 1), (3209, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_3209)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_83561 : Nat.Prime 83561 :=
  Repeated53Levels.prime_of_lucas 83561 3 5 [(2, 3), (5, 1), (2089, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2089)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_84697 : Nat.Prime 84697 :=
  Repeated53Levels.prime_of_lucas 84697 11 5 [(2, 3), (3, 1), (3529, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_3529)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_86381 : Nat.Prime 86381 :=
  Repeated53Levels.prime_of_lucas 86381 3 5 [(2, 2), (5, 1), (7, 1), (617, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 617))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_94531 : Nat.Prime 94531 :=
  Repeated53Levels.prime_of_lucas 94531 10 5 [(2, 1), (3, 1), (5, 1), (23, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_96377 : Nat.Prime 96377 :=
  Repeated53Levels.prime_of_lucas 96377 3 5 [(2, 3), (7, 1), (1721, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact lucas_1721)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_98057 : Nat.Prime 98057 :=
  Repeated53Levels.prime_of_lucas 98057 3 5 [(2, 3), (7, 1), (17, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_99109 : Nat.Prime 99109 :=
  Repeated53Levels.prime_of_lucas 99109 6 5 [(2, 2), (3, 2), (2753, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_2753)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_99871 : Nat.Prime 99871 :=
  Repeated53Levels.prime_of_lucas 99871 3 5 [(2, 1), (3, 1), (5, 1), (3329, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_3329)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_108893 : Nat.Prime 108893 :=
  Repeated53Levels.prime_of_lucas 108893 3 5 [(2, 2), (7, 1), (3889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact lucas_3889)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_114089 : Nat.Prime 114089 :=
  Repeated53Levels.prime_of_lucas 114089 3 5 [(2, 3), (13, 1), (1097, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact lucas_1097)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_116833 : Nat.Prime 116833 :=
  Repeated53Levels.prime_of_lucas 116833 5 5 [(2, 5), (3, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_1217)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_121441 : Nat.Prime 121441 :=
  Repeated53Levels.prime_of_lucas 121441 7 5 [(2, 5), (3, 1), (5, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_124193 : Nat.Prime 124193 :=
  Repeated53Levels.prime_of_lucas 124193 3 5 [(2, 5), (3881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3881)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_126761 : Nat.Prime 126761 :=
  Repeated53Levels.prime_of_lucas 126761 3 5 [(2, 3), (5, 1), (3169, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_3169)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_152197 : Nat.Prime 152197 :=
  Repeated53Levels.prime_of_lucas 152197 5 5 [(2, 2), (3, 1), (11, 1), (1153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact lucas_1153)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_157877 : Nat.Prime 157877 :=
  Repeated53Levels.prime_of_lucas 157877 3 5 [(2, 2), (29, 1), (1361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_1361)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_162293 : Nat.Prime 162293 :=
  Repeated53Levels.prime_of_lucas 162293 3 5 [(2, 2), (13, 1), (3121, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact lucas_3121)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_164233 : Nat.Prime 164233 :=
  Repeated53Levels.prime_of_lucas 164233 5 5 [(2, 3), (3, 2), (2281, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_2281)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_189061 : Nat.Prime 189061 :=
  Repeated53Levels.prime_of_lucas 189061 10 5 [(2, 2), (3, 1), (5, 1), (23, 1), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_199741 : Nat.Prime 199741 :=
  Repeated53Levels.prime_of_lucas 199741 10 5 [(2, 2), (3, 1), (5, 1), (3329, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_3329)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_237701 : Nat.Prime 237701 :=
  Repeated53Levels.prime_of_lucas 237701 3 5 [(2, 2), (5, 2), (2377, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2377)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_244381 : Nat.Prime 244381 :=
  Repeated53Levels.prime_of_lucas 244381 13 5 [(2, 2), (3, 1), (5, 1), (4073, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_4073)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_247613 : Nat.Prime 247613 :=
  Repeated53Levels.prime_of_lucas 247613 2 5 [(2, 2), (103, 1), (601, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103)
      · exact (by norm_num : Nat.Prime 601))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_275641 : Nat.Prime 275641 :=
  Repeated53Levels.prime_of_lucas 275641 47 5 [(2, 3), (3, 1), (5, 1), (2297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2297)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_292493 : Nat.Prime 292493 :=
  Repeated53Levels.prime_of_lucas 292493 3 5 [(2, 2), (83, 1), (881, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 881))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_380797 : Nat.Prime 380797 :=
  Repeated53Levels.prime_of_lucas 380797 5 5 [(2, 2), (3, 1), (13, 1), (2441, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact lucas_2441)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_529577 : Nat.Prime 529577 :=
  Repeated53Levels.prime_of_lucas 529577 3 5 [(2, 3), (53, 1), (1249, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 53)
      · exact lucas_1249)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_548557 : Nat.Prime 548557 :=
  Repeated53Levels.prime_of_lucas 548557 5 5 [(2, 2), (3, 1), (17, 1), (2689, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact lucas_2689)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_621097 : Nat.Prime 621097 :=
  Repeated53Levels.prime_of_lucas 621097 5 5 [(2, 3), (3, 1), (7, 1), (3697, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact lucas_3697)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_641101 : Nat.Prime 641101 :=
  Repeated53Levels.prime_of_lucas 641101 6 5 [(2, 2), (3, 1), (5, 2), (2137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2137)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_689713 : Nat.Prime 689713 :=
  Repeated53Levels.prime_of_lucas 689713 5 5 [(2, 4), (3, 1), (14369, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_14369)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_802073 : Nat.Prime 802073 :=
  Repeated53Levels.prime_of_lucas 802073 3 5 [(2, 3), (107, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 107)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1094417 : Nat.Prime 1094417 :=
  Repeated53Levels.prime_of_lucas 1094417 3 6 [(2, 4), (73, 1), (937, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73)
      · exact (by norm_num : Nat.Prime 937))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1279937 : Nat.Prime 1279937 :=
  Repeated53Levels.prime_of_lucas 1279937 11 6 [(2, 6), (7, 1), (2857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact lucas_2857)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1299437 : Nat.Prime 1299437 :=
  Repeated53Levels.prime_of_lucas 1299437 3 6 [(2, 2), (163, 1), (1993, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 163)
      · exact lucas_1993)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1320199 : Nat.Prime 1320199 :=
  Repeated53Levels.prime_of_lucas 1320199 6 6 [(2, 1), (3, 1), (11, 1), (83, 1), (241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 241))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1565867 : Nat.Prime 1565867 :=
  Repeated53Levels.prime_of_lucas 1565867 2 6 [(2, 1), (19, 1), (89, 1), (463, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 89)
      · exact (by norm_num : Nat.Prime 463))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1696861 : Nat.Prime 1696861 :=
  Repeated53Levels.prime_of_lucas 1696861 6 6 [(2, 2), (3, 2), (5, 1), (11, 1), (857, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 857))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2282897 : Nat.Prime 2282897 :=
  Repeated53Levels.prime_of_lucas 2282897 3 6 [(2, 4), (7, 1), (11, 1), (17, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2288249 : Nat.Prime 2288249 :=
  Repeated53Levels.prime_of_lucas 2288249 3 6 [(2, 3), (103, 1), (2777, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 103)
      · exact lucas_2777)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2640397 : Nat.Prime 2640397 :=
  Repeated53Levels.prime_of_lucas 2640397 13 6 [(2, 2), (3, 1), (11, 1), (83, 1), (241, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 83)
      · exact (by norm_num : Nat.Prime 241))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2786321 : Nat.Prime 2786321 :=
  Repeated53Levels.prime_of_lucas 2786321 3 6 [(2, 4), (5, 1), (29, 1), (1201, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_1201)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3125257 : Nat.Prime 3125257 :=
  Repeated53Levels.prime_of_lucas 3125257 13 6 [(2, 3), (3, 1), (107, 1), (1217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 107)
      · exact lucas_1217)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_3424073 : Nat.Prime 3424073 :=
  Repeated53Levels.prime_of_lucas 3424073 3 6 [(2, 3), (17, 2), (1481, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact lucas_1481)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4113029 : Nat.Prime 4113029 :=
  Repeated53Levels.prime_of_lucas 4113029 3 6 [(2, 2), (257, 1), (4001, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 257)
      · exact lucas_4001)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4202269 : Nat.Prime 4202269 :=
  Repeated53Levels.prime_of_lucas 4202269 6 6 [(2, 2), (3, 1), (7, 1), (19, 1), (2633, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 19)
      · exact lucas_2633)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4540429 : Nat.Prime 4540429 :=
  Repeated53Levels.prime_of_lucas 4540429 6 6 [(2, 2), (3, 3), (17, 1), (2473, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact lucas_2473)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4640777 : Nat.Prime 4640777 :=
  Repeated53Levels.prime_of_lucas 4640777 3 6 [(2, 3), (7, 1), (79, 1), (1049, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 79)
      · exact lucas_1049)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4654387 : Nat.Prime 4654387 :=
  Repeated53Levels.prime_of_lucas 4654387 2 6 [(2, 1), (3, 2), (11, 2), (2137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact lucas_2137)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_6692261 : Nat.Prime 6692261 :=
  Repeated53Levels.prime_of_lucas 6692261 3 6 [(2, 2), (5, 1), (101, 1), (3313, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 101)
      · exact lucas_3313)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_13371103 : Nat.Prime 13371103 :=
  Repeated53Levels.prime_of_lucas 13371103 3 6 [(2, 1), (3, 3), (247613, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_247613)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_13806211 : Nat.Prime 13806211 :=
  Repeated53Levels.prime_of_lucas 13806211 12 6 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (23, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_17273689 : Nat.Prime 17273689 :=
  Repeated53Levels.prime_of_lucas 17273689 17 7 [(2, 3), (3, 1), (233, 1), (3089, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 233)
      · exact lucas_3089)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_19115597 : Nat.Prime 19115597 :=
  Repeated53Levels.prime_of_lucas 19115597 3 7 [(2, 2), (19, 1), (97, 1), (2593, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 97)
      · exact lucas_2593)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_20360897 : Nat.Prime 20360897 :=
  Repeated53Levels.prime_of_lucas 20360897 3 7 [(2, 6), (83, 1), (3833, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 83)
      · exact lucas_3833)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_20464937 : Nat.Prime 20464937 :=
  Repeated53Levels.prime_of_lucas 20464937 3 7 [(2, 3), (1069, 1), (2393, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_1069
      · exact lucas_2393)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_28564009 : Nat.Prime 28564009 :=
  Repeated53Levels.prime_of_lucas 28564009 7 7 [(2, 3), (3, 1), (11, 1), (257, 1), (421, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 257)
      · exact (by norm_num : Nat.Prime 421))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_53484413 : Nat.Prime 53484413 :=
  Repeated53Levels.prime_of_lucas 53484413 2 7 [(2, 2), (13371103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_13371103)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_62248793 : Nat.Prime 62248793 :=
  Repeated53Levels.prime_of_lucas 62248793 3 7 [(2, 3), (61, 1), (199, 1), (641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 61)
      · exact (by norm_num : Nat.Prime 199)
      · exact (by norm_num : Nat.Prime 641))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_93757711 : Nat.Prime 93757711 :=
  Repeated53Levels.prime_of_lucas 93757711 19 7 [(2, 1), (3, 1), (5, 1), (3125257, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_3125257)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_94831441 : Nat.Prime 94831441 :=
  Repeated53Levels.prime_of_lucas 94831441 7 7 [(2, 4), (3, 1), (5, 1), (11, 1), (17, 1), (2113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact lucas_2113)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_148784749 : Nat.Prime 148784749 :=
  Repeated53Levels.prime_of_lucas 148784749 10 7 [(2, 2), (3, 1), (7, 1), (17, 1), (31, 1), (3361, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 31)
      · exact lucas_3361)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_181079753 : Nat.Prime 181079753 :=
  Repeated53Levels.prime_of_lucas 181079753 3 7 [(2, 3), (7, 1), (823, 1), (3929, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 823)
      · exact lucas_3929)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_187469921 : Nat.Prime 187469921 :=
  Repeated53Levels.prime_of_lucas 187469921 13 7 [(2, 5), (5, 1), (11, 1), (29, 1), (3673, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_3673)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_189662881 : Nat.Prime 189662881 :=
  Repeated53Levels.prime_of_lucas 189662881 29 7 [(2, 5), (3, 1), (5, 1), (11, 1), (17, 1), (2113, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 17)
      · exact lucas_2113)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_235838423 : Nat.Prime 235838423 :=
  Repeated53Levels.prime_of_lucas 235838423 5 7 [(2, 1), (971, 1), (121441, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 971)
      · exact lucas_121441)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_592880653 : Nat.Prime 592880653 :=
  Repeated53Levels.prime_of_lucas 592880653 6 8 [(2, 2), (3, 2), (7, 1), (13, 1), (137, 1), (1321, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 137)
      · exact lucas_1321)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_860772989 : Nat.Prime 860772989 :=
  Repeated53Levels.prime_of_lucas 860772989 3 8 [(2, 2), (3257, 1), (66071, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact lucas_3257
      · exact lucas_66071)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1283625913 : Nat.Prime 1283625913 :=
  Repeated53Levels.prime_of_lucas 1283625913 5 8 [(2, 3), (3, 1), (53484413, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_53484413)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1508116661 : Nat.Prime 1508116661 :=
  Repeated53Levels.prime_of_lucas 1508116661 3 8 [(2, 2), (5, 1), (769, 1), (98057, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 769)
      · exact lucas_98057)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_2788854623 : Nat.Prime 2788854623 :=
  Repeated53Levels.prime_of_lucas 2788854623 5 8 [(2, 1), (101, 1), (13806211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 101)
      · exact lucas_13806211)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_14170964957 : Nat.Prime 14170964957 :=
  Repeated53Levels.prime_of_lucas 14170964957 3 9 [(2, 2), (29, 1), (2161, 1), (56531, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_2161
      · exact lucas_56531)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_16733127737 : Nat.Prime 16733127737 :=
  Repeated53Levels.prime_of_lucas 16733127737 3 9 [(2, 3), (13, 1), (313, 1), (331, 1), (1553, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 313)
      · exact (by norm_num : Nat.Prime 331)
      · exact lucas_1553)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_20405494957 : Nat.Prime 20405494957 :=
  Repeated53Levels.prime_of_lucas 20405494957 14 9 [(2, 2), (3, 1), (7, 1), (11, 1), (953, 1), (23173, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 953)
      · exact lucas_23173)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23233706849 : Nat.Prime 23233706849 :=
  Repeated53Levels.prime_of_lucas 23233706849 7 9 [(2, 5), (11, 1), (67, 1), (547, 1), (1801, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 67)
      · exact (by norm_num : Nat.Prime 547)
      · exact lucas_1801)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_32581404001 : Nat.Prime 32581404001 :=
  Repeated53Levels.prime_of_lucas 32581404001 23 9 [(2, 5), (3, 2), (5, 3), (359, 1), (2521, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 359)
      · exact lucas_2521)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_36716449417 : Nat.Prime 36716449417 :=
  Repeated53Levels.prime_of_lucas 36716449417 11 9 [(2, 3), (3, 1), (977, 1), (1565867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 977)
      · exact lucas_1565867)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_55665356141 : Nat.Prime 55665356141 :=
  Repeated53Levels.prime_of_lucas 55665356141 3 9 [(2, 2), (5, 1), (101, 1), (1193, 1), (23099, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 101)
      · exact lucas_1193
      · exact lucas_23099)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_94046224813 : Nat.Prime 94046224813 :=
  Repeated53Levels.prime_of_lucas 94046224813 6 10 [(2, 2), (3, 1), (3433, 1), (2282897, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_3433
      · exact lucas_2282897)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_141912771239 : Nat.Prime 141912771239 :=
  Repeated53Levels.prime_of_lucas 141912771239 13 10 [(2, 1), (7, 1), (503, 1), (1049, 1), (19211, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 503)
      · exact lucas_1049
      · exact lucas_19211)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1591150987961 : Nat.Prime 1591150987961 :=
  Repeated53Levels.prime_of_lucas 1591150987961 3 11 [(2, 3), (5, 1), (19, 1), (1913, 1), (1094417, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19)
      · exact lucas_1913
      · exact lucas_1094417)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4702664630197 : Nat.Prime 4702664630197 :=
  Repeated53Levels.prime_of_lucas 4702664630197 5 11 [(2, 2), (3, 2), (13, 1), (17, 1), (857, 1), (689713, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 857)
      · exact lucas_689713)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_33714884229217 : Nat.Prime 33714884229217 :=
  Repeated53Levels.prime_of_lucas 33714884229217 5 12 [(2, 5), (3, 1), (523, 1), (15091, 1), (44497, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 523)
      · exact lucas_15091
      · exact lucas_44497)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_52021685793601 : Nat.Prime 52021685793601 :=
  Repeated53Levels.prime_of_lucas 52021685793601 7 12 [(2, 6), (3, 2), (5, 2), (2129, 1), (1696861, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2129
      · exact lucas_1696861)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_68415036481349 : Nat.Prime 68415036481349 :=
  Repeated53Levels.prime_of_lucas 68415036481349 3 12 [(2, 2), (29, 1), (3617, 1), (4481, 1), (36389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_3617
      · exact lucas_4481
      · exact lucas_36389)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_76632896469061 : Nat.Prime 76632896469061 :=
  Repeated53Levels.prime_of_lucas 76632896469061 2 12 [(2, 2), (3, 3), (5, 1), (141912771239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_141912771239)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_104043371587201 : Nat.Prime 104043371587201 :=
  Repeated53Levels.prime_of_lucas 104043371587201 11 12 [(2, 7), (3, 2), (5, 2), (2129, 1), (1696861, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_2129
      · exact lucas_1696861)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_110366155999741 : Nat.Prime 110366155999741 :=
  Repeated53Levels.prime_of_lucas 110366155999741 10 12 [(2, 2), (3, 1), (5, 1), (1433, 1), (1283625913, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact lucas_1433
      · exact lucas_1283625913)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_4163542550985749 : Nat.Prime 4163542550985749 :=
  Repeated53Levels.prime_of_lucas 4163542550985749 10 13 [(2, 2), (7, 1), (17, 1), (29, 1), (3217, 1), (93757711, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29)
      · exact lucas_3217
      · exact lucas_93757711)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_541028249071570661 : Nat.Prime 541028249071570661 :=
  Repeated53Levels.prime_of_lucas 541028249071570661 10 15 [(2, 2), (5, 1), (353, 1), (76632896469061, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 353)
      · exact lucas_76632896469061)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_1814386872997138213 : Nat.Prime 1814386872997138213 :=
  Repeated53Levels.prime_of_lucas 1814386872997138213 13 16 [(2, 2), (3, 2), (457, 1), (2897, 1), (8179, 1), (4654387, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 457)
      · exact lucas_2897
      · exact lucas_8179
      · exact lucas_4654387)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_6773252811881236867 : Nat.Prime 6773252811881236867 :=
  Repeated53Levels.prime_of_lucas 6773252811881236867 2 16 [(2, 1), (3, 2), (11161, 1), (33714884229217, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact lucas_11161
      · exact lucas_33714884229217)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_27355152184604175317 : Nat.Prime 27355152184604175317 :=
  Repeated53Levels.prime_of_lucas 27355152184604175317 3 17 [(2, 2), (7, 1), (11, 1), (37, 1), (3041, 1), (3347, 1), (235838423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 37)
      · exact lucas_3041
      · exact lucas_3347
      · exact lucas_235838423)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
private theorem lucas_23360190343863455255753897 : Nat.Prime 23360190343863455255753897 :=
  Repeated53Levels.prime_of_lucas 23360190343863455255753897 3 22 [(2, 3), (593, 1), (727, 1), (6773252811881236867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 593)
      · exact (by norm_num : Nat.Prime 727)
      · exact lucas_6773252811881236867)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
/-- Certified prime divisors excluded from the odd half of the binary exponent. -/
def forbidden : List ℕ :=
  [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457, 521, 569, 577, 593, 601, 617, 641, 673, 761, 769, 809, 857, 881, 929, 937, 953, 977, 1009, 1033, 1049, 1097, 1129, 1153, 1193, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1433, 1481, 1489, 1553, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1801, 1873, 1889, 1913, 1993, 2017, 2081, 2089, 2113, 2129, 2137, 2153, 2161, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2521, 2593, 2609, 2617, 2633, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2897, 2953, 2969, 3001, 3041, 3049, 3089, 3121, 3137, 3169, 3209, 3217, 3257, 3313, 3329, 3361, 3433, 3449, 3457, 3529, 3593, 3617, 3673, 3697, 3769, 3793, 3833, 3881, 3889, 3929, 4001, 4049, 4057, 4073]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem impossible {n p u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (factor : n.factorization 2 = (2*p)*u) (ou : Odd u)
    (m2 : 2 ∈ n.primeFactors) (hp : p ∈ forbidden) : False := by
  simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have m137 : 137 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 137) (by decide) (bin_edge factor ou (by decide +kernel : 137 ∣ 2^(2*17)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*17)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m137 m5 (by decide) (ordinary_edge h uniq m137 (by decide) (by decide) (by decide : 3 ∣ 137+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m10169 : 10169 ∈ n.primeFactors := successor h m2 lucas_10169 (by decide) (bin_edge factor ou (by decide +kernel : 10169 ∣ 2^(2*41)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m10169 (by decide) (by decide) (by decide : 3^2 ∣ 10169+1)).trans (single_dvd h m10169)
  · have m293 : 293 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 293) (by decide) (bin_edge factor ou (by decide +kernel : 293 ∣ 2^(2*73)+1))
    apply no_square uniq (by norm_num : Nat.Prime 7) (by decide) (by decide)
    exact (ordinary_edge h uniq m293 (by decide) (by decide) (by decide : 7^2 ∣ 293+1)).trans (single_dvd h m293)
  · have m1069 : 1069 ∈ n.primeFactors := successor h m2 lucas_1069 (by decide) (bin_edge factor ou (by decide +kernel : 1069 ∣ 2^(2*89)+1))
    have m107 : 107 ∈ n.primeFactors := successor h m1069 (by norm_num : Nat.Prime 107) (by decide) (ordinary_edge h uniq m1069 (by decide) (by decide) (by decide : 107 ∣ 1069+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m107 (by decide) (by decide) (by decide : 3^2 ∣ 107+1)).trans (single_dvd h m107)
  · have m389 : 389 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 389) (by decide) (bin_edge factor ou (by decide +kernel : 389 ∣ 2^(2*97)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m389 m2 (by decide) (ordinary_edge h uniq m389 (by decide) (by decide) (by decide : 5 ∣ 389+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*97)+1))
  · have m58309 : 58309 ∈ n.primeFactors := successor h m2 lucas_58309 (by decide) (bin_edge factor ou (by decide +kernel : 58309 ∣ 2^(2*113)+1))
    apply no_square uniq (by norm_num : Nat.Prime 7) (by decide) (by decide)
    exact (ordinary_edge h uniq m58309 (by decide) (by decide) (by decide : 7^2 ∣ 58309+1)).trans (single_dvd h m58309)
  · have m189061 : 189061 ∈ n.primeFactors := successor h m2 lucas_189061 (by decide) (bin_edge factor ou (by decide +kernel : 189061 ∣ 2^(2*137)+1))
    have m94531 : 94531 ∈ n.primeFactors := successor h m189061 lucas_94531 (by decide) (ordinary_edge h uniq m189061 (by decide) (by decide) (by decide : 94531 ∣ 189061+1))
    have m23633 : 23633 ∈ n.primeFactors := successor h m94531 lucas_23633 (by decide) (ordinary_edge h uniq m94531 (by decide) (by decide) (by decide : 23633 ∣ 94531+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m23633 (by decide) (by decide) (by decide : 3^2 ∣ 23633+1)).trans (single_dvd h m23633)
  · have m773 : 773 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 773) (by decide) (bin_edge factor ou (by decide +kernel : 773 ∣ 2^(2*193)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m773 (by decide) (by decide) (by decide : 3^2 ∣ 773+1)).trans (single_dvd h m773)
  · have m30757 : 30757 ∈ n.primeFactors := successor h m2 lucas_30757 (by decide) (bin_edge factor ou (by decide +kernel : 30757 ∣ 2^(2*233)+1))
    apply no_square uniq (by norm_num : Nat.Prime 13) (by decide) (by decide)
    exact (ordinary_edge h uniq m30757 (by decide) (by decide) (by decide : 13^2 ∣ 30757+1)).trans (single_dvd h m30757)
  · have m2640397 : 2640397 ∈ n.primeFactors := successor h m2 lucas_2640397 (by decide) (bin_edge factor ou (by decide +kernel : 2640397 ∣ 2^(2*241)+1))
    have m1320199 : 1320199 ∈ n.primeFactors := successor h m2640397 lucas_1320199 (by decide) (ordinary_edge h uniq m2640397 (by decide) (by decide) (by decide : 1320199 ∣ 2640397+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m1320199 (by decide) (by decide) (by decide : 5^2 ∣ 1320199+1)).trans (single_dvd h m1320199)
  · have m28564009 : 28564009 ∈ n.primeFactors := successor h m2 lucas_28564009 (by decide) (bin_edge factor ou (by decide +kernel : 28564009 ∣ 2^(2*257)+1))
    have m71 : 71 ∈ n.primeFactors := successor h m28564009 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h uniq m28564009 (by decide) (by decide) (by decide : 71 ∣ 28564009+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m71 (by decide) (by decide) (by decide : 3^2 ∣ 71+1)).trans (single_dvd h m71)
  · have m3373 : 3373 ∈ n.primeFactors := successor h m2 lucas_3373 (by decide) (bin_edge factor ou (by decide +kernel : 3373 ∣ 2^(2*281)+1))
    have m241 : 241 ∈ n.primeFactors := successor h m3373 (by norm_num : Nat.Prime 241) (by decide) (ordinary_edge h uniq m3373 (by decide) (by decide) (by decide : 241 ∣ 3373+1))
    apply no_square uniq (by norm_num : Nat.Prime 11) (by decide) (by decide)
    exact (ordinary_edge h uniq m241 (by decide) (by decide) (by decide : 11^2 ∣ 241+1)).trans (single_dvd h m241)
  · have m42569 : 42569 ∈ n.primeFactors := successor h m2 lucas_42569 (by decide) (bin_edge factor ou (by decide +kernel : 42569 ∣ 2^(2*313)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m42569 (by decide) (by decide) (by decide : 3^2 ∣ 42569+1)).trans (single_dvd h m42569)
  · have m5393 : 5393 ∈ n.primeFactors := successor h m2 lucas_5393 (by decide) (bin_edge factor ou (by decide +kernel : 5393 ∣ 2^(2*337)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*337)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5393 m5 (by decide) (ordinary_edge h uniq m5393 (by decide) (by decide) (by decide : 3 ∣ 5393+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m541028249071570661 : 541028249071570661 ∈ n.primeFactors := successor h m2 lucas_541028249071570661 (by decide) (bin_edge factor ou (by decide +kernel : 541028249071570661 ∣ 2^(2*353)+1))
    have m179 : 179 ∈ n.primeFactors := successor h m541028249071570661 (by norm_num : Nat.Prime 179) (by decide) (ordinary_edge h uniq m541028249071570661 (by decide) (by decide) (by decide : 179 ∣ 541028249071570661+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m179 (by decide) (by decide) (by decide : 3^2 ∣ 179+1)).trans (single_dvd h m179)
  · have m3209 : 3209 ∈ n.primeFactors := successor h m2 lucas_3209 (by decide) (bin_edge factor ou (by decide +kernel : 3209 ∣ 2^(2*401)+1))
    have m107 : 107 ∈ n.primeFactors := successor h m3209 (by norm_num : Nat.Prime 107) (by decide) (ordinary_edge h uniq m3209 (by decide) (by decide) (by decide : 107 ∣ 3209+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m107 (by decide) (by decide) (by decide : 3^2 ∣ 107+1)).trans (single_dvd h m107)
  · have m1637 : 1637 ∈ n.primeFactors := successor h m2 lucas_1637 (by decide) (bin_edge factor ou (by decide +kernel : 1637 ∣ 2^(2*409)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1637 (by decide) (by decide) (by decide : 3^2 ∣ 1637+1)).trans (single_dvd h m1637)
  · have m1733 : 1733 ∈ n.primeFactors := successor h m2 lucas_1733 (by decide) (bin_edge factor ou (by decide +kernel : 1733 ∣ 2^(2*433)+1))
    apply no_square uniq (by norm_num : Nat.Prime 17) (by decide) (by decide)
    exact (ordinary_edge h uniq m1733 (by decide) (by decide) (by decide : 17^2 ∣ 1733+1)).trans (single_dvd h m1733)
  · have m3593 : 3593 ∈ n.primeFactors := successor h m2 lucas_3593 (by decide) (bin_edge factor ou (by decide +kernel : 3593 ∣ 2^(2*449)+1))
    have m599 : 599 ∈ n.primeFactors := successor h m3593 (by norm_num : Nat.Prime 599) (by decide) (ordinary_edge h uniq m3593 (by decide) (by decide) (by decide : 599 ∣ 3593+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m599 (by decide) (by decide) (by decide : 5^2 ∣ 599+1)).trans (single_dvd h m599)
  · have m71293 : 71293 ∈ n.primeFactors := successor h m2 lucas_71293 (by decide) (bin_edge factor ou (by decide +kernel : 71293 ∣ 2^(2*457)+1))
    have m829 : 829 ∈ n.primeFactors := successor h m71293 (by norm_num : Nat.Prime 829) (by decide) (ordinary_edge h uniq m71293 (by decide) (by decide) (by decide : 829 ∣ 71293+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m829 m2 (by decide) (ordinary_edge h uniq m829 (by decide) (by decide) (by decide : 5 ∣ 829+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*457)+1))
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*521)+1))
    have m16673 : 16673 ∈ n.primeFactors := successor h m2 lucas_16673 (by decide) (bin_edge factor ou (by decide +kernel : 16673 ∣ 2^(2*521)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m16673 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m16673 (by decide) (by decide) (by decide : 3 ∣ 16673+1))
  · have m47797 : 47797 ∈ n.primeFactors := successor h m2 lucas_47797 (by decide) (bin_edge factor ou (by decide +kernel : 47797 ∣ 2^(2*569)+1))
    have m23899 : 23899 ∈ n.primeFactors := successor h m47797 lucas_23899 (by decide) (ordinary_edge h uniq m47797 (by decide) (by decide) (by decide : 23899 ∣ 47797+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m23899 (by decide) (by decide) (by decide : 5^2 ∣ 23899+1)).trans (single_dvd h m23899)
  · have m2309 : 2309 ∈ n.primeFactors := successor h m2 lucas_2309 (by decide) (bin_edge factor ou (by decide +kernel : 2309 ∣ 2^(2*577)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m2309 m2 (by decide) (ordinary_edge h uniq m2309 (by decide) (by decide) (by decide : 5 ∣ 2309+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*577)+1))
  · have m23360190343863455255753897 : 23360190343863455255753897 ∈ n.primeFactors := successor h m2 lucas_23360190343863455255753897 (by decide) (bin_edge factor ou (by decide +kernel : 23360190343863455255753897 ∣ 2^(2*593)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m23360190343863455255753897 (by decide) (by decide) (by decide : 3^2 ∣ 23360190343863455255753897+1)).trans (single_dvd h m23360190343863455255753897)
  · have m7213 : 7213 ∈ n.primeFactors := successor h m2 lucas_7213 (by decide) (bin_edge factor ou (by decide +kernel : 7213 ∣ 2^(2*601)+1))
    have m3607 : 3607 ∈ n.primeFactors := successor h m7213 lucas_3607 (by decide) (ordinary_edge h uniq m7213 (by decide) (by decide) (by decide : 3607 ∣ 7213+1))
    have m11 : 11 ∈ n.primeFactors := successor h m3607 (by norm_num : Nat.Prime 11) (by decide) (ordinary_edge h uniq m3607 (by decide) (by decide) (by decide : 11 ∣ 3607+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*601)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m11 m5 (by decide) (ordinary_edge h uniq m11 (by decide) (by decide) (by decide : 3 ∣ 11+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m86381 : 86381 ∈ n.primeFactors := successor h m2 lucas_86381 (by decide) (bin_edge factor ou (by decide +kernel : 86381 ∣ 2^(2*617)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m86381 (by decide) (by decide) (by decide : 3^2 ∣ 86381+1)).trans (single_dvd h m86381)
  · have m62248793 : 62248793 ∈ n.primeFactors := successor h m2 lucas_62248793 (by decide) (bin_edge factor ou (by decide +kernel : 62248793 ∣ 2^(2*641)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*641)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m62248793 m5 (by decide) (ordinary_edge h uniq m62248793 (by decide) (by decide) (by decide : 3 ∣ 62248793+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m2693 : 2693 ∈ n.primeFactors := successor h m2 lucas_2693 (by decide) (bin_edge factor ou (by decide +kernel : 2693 ∣ 2^(2*673)+1))
    have m449 : 449 ∈ n.primeFactors := successor h m2693 (by norm_num : Nat.Prime 449) (by decide) (ordinary_edge h uniq m2693 (by decide) (by decide) (by decide : 449 ∣ 2693+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m449 (by decide) (by decide) (by decide : 3^2 ∣ 449+1)).trans (single_dvd h m449)
  · have m9133 : 9133 ∈ n.primeFactors := successor h m2 lucas_9133 (by decide) (bin_edge factor ou (by decide +kernel : 9133 ∣ 2^(2*761)+1))
    have m4567 : 4567 ∈ n.primeFactors := successor h m9133 lucas_4567 (by decide) (ordinary_edge h uniq m9133 (by decide) (by decide) (by decide : 4567 ∣ 9133+1))
    have m571 : 571 ∈ n.primeFactors := successor h m4567 (by norm_num : Nat.Prime 571) (by decide) (ordinary_edge h uniq m4567 (by decide) (by decide) (by decide : 571 ∣ 4567+1))
    have m11 : 11 ∈ n.primeFactors := successor h m571 (by norm_num : Nat.Prime 11) (by decide) (ordinary_edge h uniq m571 (by decide) (by decide) (by decide : 11 ∣ 571+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*761)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m11 m5 (by decide) (ordinary_edge h uniq m11 (by decide) (by decide) (by decide : 3 ∣ 11+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m1508116661 : 1508116661 ∈ n.primeFactors := successor h m2 lucas_1508116661 (by decide) (bin_edge factor ou (by decide +kernel : 1508116661 ∣ 2^(2*769)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1508116661 (by decide) (by decide) (by decide : 3^2 ∣ 1508116661+1)).trans (single_dvd h m1508116661)
  · have m6473 : 6473 ∈ n.primeFactors := successor h m2 lucas_6473 (by decide) (bin_edge factor ou (by decide +kernel : 6473 ∣ 2^(2*809)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*809)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m6473 m5 (by decide) (ordinary_edge h uniq m6473 (by decide) (by decide) (by decide : 3 ∣ 6473+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m4702664630197 : 4702664630197 ∈ n.primeFactors := successor h m2 lucas_4702664630197 (by decide) (bin_edge factor ou (by decide +kernel : 4702664630197 ∣ 2^(2*857)+1))
    have m593 : 593 ∈ n.primeFactors := successor h m4702664630197 (by norm_num : Nat.Prime 593) (by decide) (ordinary_edge h uniq m4702664630197 (by decide) (by decide) (by decide : 593 ∣ 4702664630197+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m593 (by decide) (by decide) (by decide : 3^2 ∣ 593+1)).trans (single_dvd h m593)
  · have m292493 : 292493 ∈ n.primeFactors := successor h m2 lucas_292493 (by decide) (bin_edge factor ou (by decide +kernel : 292493 ∣ 2^(2*881)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*881)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m292493 m5 (by decide) (ordinary_edge h uniq m292493 (by decide) (by decide) (by decide : 3 ∣ 292493+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m7433 : 7433 ∈ n.primeFactors := successor h m2 lucas_7433 (by decide) (bin_edge factor ou (by decide +kernel : 7433 ∣ 2^(2*929)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m7433 (by decide) (by decide) (by decide : 3^2 ∣ 7433+1)).trans (single_dvd h m7433)
  · have m802073 : 802073 ∈ n.primeFactors := successor h m2 lucas_802073 (by decide) (bin_edge factor ou (by decide +kernel : 802073 ∣ 2^(2*937)+1))
    apply no_square uniq (by norm_num : Nat.Prime 13) (by decide) (by decide)
    exact (ordinary_edge h uniq m802073 (by decide) (by decide) (by decide : 13^2 ∣ 802073+1)).trans (single_dvd h m802073)
  · have m20405494957 : 20405494957 ∈ n.primeFactors := successor h m2 lucas_20405494957 (by decide) (bin_edge factor ou (by decide +kernel : 20405494957 ∣ 2^(2*953)+1))
    have m139 : 139 ∈ n.primeFactors := successor h m20405494957 (by norm_num : Nat.Prime 139) (by decide) (ordinary_edge h uniq m20405494957 (by decide) (by decide) (by decide : 139 ∣ 20405494957+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m139 m2 (by decide) (ordinary_edge h uniq m139 (by decide) (by decide) (by decide : 5 ∣ 139+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*953)+1))
  · have m36716449417 : 36716449417 ∈ n.primeFactors := successor h m2 lucas_36716449417 (by decide) (bin_edge factor ou (by decide +kernel : 36716449417 ∣ 2^(2*977)+1))
    have m59 : 59 ∈ n.primeFactors := successor h m36716449417 (by norm_num : Nat.Prime 59) (by decide) (ordinary_edge h uniq m36716449417 (by decide) (by decide) (by decide : 59 ∣ 36716449417+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m59 m2 (by decide) (ordinary_edge h uniq m59 (by decide) (by decide) (by decide : 5 ∣ 59+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*977)+1))
  · have m12109 : 12109 ∈ n.primeFactors := successor h m2 lucas_12109 (by decide) (bin_edge factor ou (by decide +kernel : 12109 ∣ 2^(2*1009)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m12109 m2 (by decide) (ordinary_edge h uniq m12109 (by decide) (by decide) (by decide : 5 ∣ 12109+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1009)+1))
  · have m4133 : 4133 ∈ n.primeFactors := successor h m2 lucas_4133 (by decide) (bin_edge factor ou (by decide +kernel : 4133 ∣ 2^(2*1033)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1033)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m4133 m5 (by decide) (ordinary_edge h uniq m4133 (by decide) (by decide) (by decide : 3 ∣ 4133+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m4640777 : 4640777 ∈ n.primeFactors := successor h m2 lucas_4640777 (by decide) (bin_edge factor ou (by decide +kernel : 4640777 ∣ 2^(2*1049)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m4640777 (by decide) (by decide) (by decide : 3^2 ∣ 4640777+1)).trans (single_dvd h m4640777)
  · have m114089 : 114089 ∈ n.primeFactors := successor h m2 lucas_114089 (by decide) (bin_edge factor ou (by decide +kernel : 114089 ∣ 2^(2*1097)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m114089 m2 (by decide) (ordinary_edge h uniq m114089 (by decide) (by decide) (by decide : 5 ∣ 114089+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1097)+1))
  · have m4517 : 4517 ∈ n.primeFactors := successor h m2 lucas_4517 (by decide) (bin_edge factor ou (by decide +kernel : 4517 ∣ 2^(2*1129)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m4517 (by decide) (by decide) (by decide : 3^2 ∣ 4517+1)).trans (single_dvd h m4517)
  · have m152197 : 152197 ∈ n.primeFactors := successor h m2 lucas_152197 (by decide) (bin_edge factor ou (by decide +kernel : 152197 ∣ 2^(2*1153)+1))
    have m76099 : 76099 ∈ n.primeFactors := successor h m152197 lucas_76099 (by decide) (ordinary_edge h uniq m152197 (by decide) (by decide) (by decide : 76099 ∣ 152197+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m76099 (by decide) (by decide) (by decide : 5^2 ∣ 76099+1)).trans (single_dvd h m76099)
  · have m55665356141 : 55665356141 ∈ n.primeFactors := successor h m2 lucas_55665356141 (by decide) (bin_edge factor ou (by decide +kernel : 55665356141 ∣ 2^(2*1193)+1))
    have m5807 : 5807 ∈ n.primeFactors := successor h m55665356141 lucas_5807 (by decide) (ordinary_edge h uniq m55665356141 (by decide) (by decide) (by decide : 5807 ∣ 55665356141+1))
    apply no_square uniq (by norm_num : Nat.Prime 11) (by decide) (by decide)
    exact (ordinary_edge h uniq m5807 (by decide) (by decide) (by decide : 11^2 ∣ 5807+1)).trans (single_dvd h m5807)
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1201)+1))
    have m2786321 : 2786321 ∈ n.primeFactors := successor h m2 lucas_2786321 (by decide) (bin_edge factor ou (by decide +kernel : 2786321 ∣ 2^(2*1201)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m2786321 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m2786321 (by decide) (by decide) (by decide : 3 ∣ 2786321+1))
  · have m116833 : 116833 ∈ n.primeFactors := successor h m2 lucas_116833 (by decide) (bin_edge factor ou (by decide +kernel : 116833 ∣ 2^(2*1217)+1))
    have m58417 : 58417 ∈ n.primeFactors := successor h m116833 lucas_58417 (by decide) (ordinary_edge h uniq m116833 (by decide) (by decide) (by decide : 58417 ∣ 116833+1))
    have m29209 : 29209 ∈ n.primeFactors := successor h m58417 lucas_29209 (by decide) (ordinary_edge h uniq m58417 (by decide) (by decide) (by decide : 29209 ∣ 58417+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m29209 m2 (by decide) (ordinary_edge h uniq m29209 (by decide) (by decide) (by decide : 5 ∣ 29209+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1217)+1))
  · have m529577 : 529577 ∈ n.primeFactors := successor h m2 lucas_529577 (by decide) (bin_edge factor ou (by decide +kernel : 529577 ∣ 2^(2*1249)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m529577 (by decide) (by decide) (by decide : 3^2 ∣ 529577+1)).trans (single_dvd h m529577)
  · have m10313 : 10313 ∈ n.primeFactors := successor h m2 lucas_10313 (by decide) (bin_edge factor ou (by decide +kernel : 10313 ∣ 2^(2*1289)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m10313 (by decide) (by decide) (by decide : 3^2 ∣ 10313+1)).trans (single_dvd h m10313)
  · have m5189 : 5189 ∈ n.primeFactors := successor h m2 lucas_5189 (by decide) (bin_edge factor ou (by decide +kernel : 5189 ∣ 2^(2*1297)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m5189 m2 (by decide) (ordinary_edge h uniq m5189 (by decide) (by decide) (by decide : 5 ∣ 5189+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1297)+1))
  · have m592880653 : 592880653 ∈ n.primeFactors := successor h m2 lucas_592880653 (by decide) (bin_edge factor ou (by decide +kernel : 592880653 ∣ 2^(2*1321)+1))
    have m47 : 47 ∈ n.primeFactors := successor h m592880653 (by norm_num : Nat.Prime 47) (by decide) (ordinary_edge h uniq m592880653 (by decide) (by decide) (by decide : 47 ∣ 592880653+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1321)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m47 m5 (by decide) (ordinary_edge h uniq m47 (by decide) (by decide) (by decide : 3 ∣ 47+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m157877 : 157877 ∈ n.primeFactors := successor h m2 lucas_157877 (by decide) (bin_edge factor ou (by decide +kernel : 157877 ∣ 2^(2*1361)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m157877 (by decide) (by decide) (by decide : 3^2 ∣ 157877+1)).trans (single_dvd h m157877)
  · have m11273 : 11273 ∈ n.primeFactors := successor h m2 lucas_11273 (by decide) (bin_edge factor ou (by decide +kernel : 11273 ∣ 2^(2*1409)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1409)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m11273 m5 (by decide) (ordinary_edge h uniq m11273 (by decide) (by decide) (by decide : 3 ∣ 11273+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m110366155999741 : 110366155999741 ∈ n.primeFactors := successor h m2 lucas_110366155999741 (by decide) (bin_edge factor ou (by decide +kernel : 110366155999741 ∣ 2^(2*1433)+1))
    apply no_square uniq (by norm_num : Nat.Prime 19) (by decide) (by decide)
    exact (ordinary_edge h uniq m110366155999741 (by decide) (by decide) (by decide : 19^2 ∣ 110366155999741+1)).trans (single_dvd h m110366155999741)
  · have m3424073 : 3424073 ∈ n.primeFactors := successor h m2 lucas_3424073 (by decide) (bin_edge factor ou (by decide +kernel : 3424073 ∣ 2^(2*1481)+1))
    have m449 : 449 ∈ n.primeFactors := successor h m3424073 (by norm_num : Nat.Prime 449) (by decide) (ordinary_edge h uniq m3424073 (by decide) (by decide) (by decide : 449 ∣ 3424073+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m449 (by decide) (by decide) (by decide : 3^2 ∣ 449+1)).trans (single_dvd h m449)
  · have m59561 : 59561 ∈ n.primeFactors := successor h m2 lucas_59561 (by decide) (bin_edge factor ou (by decide +kernel : 59561 ∣ 2^(2*1489)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m59561 (by decide) (by decide) (by decide : 3^2 ∣ 59561+1)).trans (single_dvd h m59561)
  · have m16733127737 : 16733127737 ∈ n.primeFactors := successor h m2 lucas_16733127737 (by decide) (bin_edge factor ou (by decide +kernel : 16733127737 ∣ 2^(2*1553)+1))
    have m2788854623 : 2788854623 ∈ n.primeFactors := successor h m16733127737 lucas_2788854623 (by decide) (ordinary_edge h uniq m16733127737 (by decide) (by decide) (by decide : 2788854623 ∣ 16733127737+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m2788854623 (by decide) (by decide) (by decide : 3^2 ∣ 2788854623+1)).trans (single_dvd h m2788854623)
  · have m12809 : 12809 ∈ n.primeFactors := successor h m2 lucas_12809 (by decide) (bin_edge factor ou (by decide +kernel : 12809 ∣ 2^(2*1601)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m12809 m2 (by decide) (ordinary_edge h uniq m12809 (by decide) (by decide) (by decide : 5 ∣ 12809+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1601)+1))
  · have m19309 : 19309 ∈ n.primeFactors := successor h m2 lucas_19309 (by decide) (bin_edge factor ou (by decide +kernel : 19309 ∣ 2^(2*1609)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m19309 m2 (by decide) (ordinary_edge h uniq m19309 (by decide) (by decide) (by decide : 5 ∣ 19309+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1609)+1))
  · have m26513 : 26513 ∈ n.primeFactors := successor h m2 lucas_26513 (by decide) (bin_edge factor ou (by decide +kernel : 26513 ∣ 2^(2*1657)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m26513 (by decide) (by decide) (by decide : 3^2 ∣ 26513+1)).trans (single_dvd h m26513)
  · have m13577 : 13577 ∈ n.primeFactors := successor h m2 lucas_13577 (by decide) (bin_edge factor ou (by decide +kernel : 13577 ∣ 2^(2*1697)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1697)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m13577 m5 (by decide) (ordinary_edge h uniq m13577 (by decide) (by decide) (by decide : 3 ∣ 13577+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m96377 : 96377 ∈ n.primeFactors := successor h m2 lucas_96377 (by decide) (bin_edge factor ou (by decide +kernel : 96377 ∣ 2^(2*1721)+1))
    have m16063 : 16063 ∈ n.primeFactors := successor h m96377 lucas_16063 (by decide) (ordinary_edge h uniq m96377 (by decide) (by decide) (by decide : 16063 ∣ 96377+1))
    have m251 : 251 ∈ n.primeFactors := successor h m16063 (by norm_num : Nat.Prime 251) (by decide) (ordinary_edge h uniq m16063 (by decide) (by decide) (by decide : 251 ∣ 16063+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m251 (by decide) (by decide) (by decide : 3^2 ∣ 251+1)).trans (single_dvd h m251)
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*1753)+1))
    have m7013 : 7013 ∈ n.primeFactors := successor h m2 lucas_7013 (by decide) (bin_edge factor ou (by decide +kernel : 7013 ∣ 2^(2*1753)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m7013 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m7013 (by decide) (by decide) (by decide : 3 ∣ 7013+1))
  · have m7109 : 7109 ∈ n.primeFactors := successor h m2 lucas_7109 (by decide) (bin_edge factor ou (by decide +kernel : 7109 ∣ 2^(2*1777)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m7109 (by decide) (by decide) (by decide : 3^2 ∣ 7109+1)).trans (single_dvd h m7109)
  · have m23233706849 : 23233706849 ∈ n.primeFactors := successor h m2 lucas_23233706849 (by decide) (bin_edge factor ou (by decide +kernel : 23233706849 ∣ 2^(2*1801)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m23233706849 (by decide) (by decide) (by decide : 5^2 ∣ 23233706849+1)).trans (single_dvd h m23233706849)
  · have m44953 : 44953 ∈ n.primeFactors := successor h m2 lucas_44953 (by decide) (bin_edge factor ou (by decide +kernel : 44953 ∣ 2^(2*1873)+1))
    apply no_square uniq (by norm_num : Nat.Prime 13) (by decide) (by decide)
    exact (ordinary_edge h uniq m44953 (by decide) (by decide) (by decide : 13^2 ∣ 44953+1)).trans (single_dvd h m44953)
  · have m45337 : 45337 ∈ n.primeFactors := successor h m2 lucas_45337 (by decide) (bin_edge factor ou (by decide +kernel : 45337 ∣ 2^(2*1889)+1))
    have m22669 : 22669 ∈ n.primeFactors := successor h m45337 lucas_22669 (by decide) (ordinary_edge h uniq m45337 (by decide) (by decide) (by decide : 22669 ∣ 45337+1))
    have m2267 : 2267 ∈ n.primeFactors := successor h m22669 lucas_2267 (by decide) (ordinary_edge h uniq m22669 (by decide) (by decide) (by decide : 2267 ∣ 22669+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m2267 (by decide) (by decide) (by decide : 3^2 ∣ 2267+1)).trans (single_dvd h m2267)
  · have m1591150987961 : 1591150987961 ∈ n.primeFactors := successor h m2 lucas_1591150987961 (by decide) (bin_edge factor ou (by decide +kernel : 1591150987961 ∣ 2^(2*1913)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1591150987961 (by decide) (by decide) (by decide : 3^2 ∣ 1591150987961+1)).trans (single_dvd h m1591150987961)
  · have m1299437 : 1299437 ∈ n.primeFactors := successor h m2 lucas_1299437 (by decide) (bin_edge factor ou (by decide +kernel : 1299437 ∣ 2^(2*1993)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1299437 (by decide) (by decide) (by decide : 3^2 ∣ 1299437+1)).trans (single_dvd h m1299437)
  · have m8069 : 8069 ∈ n.primeFactors := successor h m2 lucas_8069 (by decide) (bin_edge factor ou (by decide +kernel : 8069 ∣ 2^(2*2017)+1))
    have m269 : 269 ∈ n.primeFactors := successor h m8069 (by norm_num : Nat.Prime 269) (by decide) (ordinary_edge h uniq m8069 (by decide) (by decide) (by decide : 269 ∣ 8069+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m269 (by decide) (by decide) (by decide : 3^2 ∣ 269+1)).trans (single_dvd h m269)
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2081)+1))
    have m41621 : 41621 ∈ n.primeFactors := successor h m2 lucas_41621 (by decide) (bin_edge factor ou (by decide +kernel : 41621 ∣ 2^(2*2081)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m41621 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m41621 (by decide) (by decide) (by decide : 3 ∣ 41621+1))
  · have m83561 : 83561 ∈ n.primeFactors := successor h m2 lucas_83561 (by decide) (bin_edge factor ou (by decide +kernel : 83561 ∣ 2^(2*2089)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2089)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m83561 m5 (by decide) (ordinary_edge h uniq m83561 (by decide) (by decide) (by decide : 3 ∣ 83561+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m189662881 : 189662881 ∈ n.primeFactors := successor h m2 lucas_189662881 (by decide) (bin_edge factor ou (by decide +kernel : 189662881 ∣ 2^(2*2113)+1))
    have m94831441 : 94831441 ∈ n.primeFactors := successor h m189662881 lucas_94831441 (by decide) (ordinary_edge h uniq m189662881 (by decide) (by decide) (by decide : 94831441 ∣ 189662881+1))
    have m79 : 79 ∈ n.primeFactors := successor h m94831441 (by norm_num : Nat.Prime 79) (by decide) (ordinary_edge h uniq m94831441 (by decide) (by decide) (by decide : 79 ∣ 94831441+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m79 m2 (by decide) (ordinary_edge h uniq m79 (by decide) (by decide) (by decide : 5 ∣ 79+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2113)+1))
  · have m104043371587201 : 104043371587201 ∈ n.primeFactors := successor h m2 lucas_104043371587201 (by decide) (bin_edge factor ou (by decide +kernel : 104043371587201 ∣ 2^(2*2129)+1))
    have m52021685793601 : 52021685793601 ∈ n.primeFactors := successor h m104043371587201 lucas_52021685793601 (by decide) (ordinary_edge h uniq m104043371587201 (by decide) (by decide) (by decide : 52021685793601 ∣ 104043371587201+1))
    have m1289 : 1289 ∈ n.primeFactors := successor h m52021685793601 lucas_1289 (by decide) (ordinary_edge h uniq m52021685793601 (by decide) (by decide) (by decide : 1289 ∣ 52021685793601+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m2 m1289 (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2129)+1)) (ordinary_edge h uniq m1289 (by decide) (by decide) (by decide : 5 ∣ 1289+1))
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2137)+1))
    have m641101 : 641101 ∈ n.primeFactors := successor h m2 lucas_641101 (by decide) (bin_edge factor ou (by decide +kernel : 641101 ∣ 2^(2*2137)+1))
    have m11 : 11 ∈ n.primeFactors := successor h m641101 (by norm_num : Nat.Prime 11) (by decide) (ordinary_edge h uniq m641101 (by decide) (by decide) (by decide : 11 ∣ 641101+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m11 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m11 (by decide) (by decide) (by decide : 3 ∣ 11+1))
  · have m51673 : 51673 ∈ n.primeFactors := successor h m2 lucas_51673 (by decide) (bin_edge factor ou (by decide +kernel : 51673 ∣ 2^(2*2153)+1))
    have m3691 : 3691 ∈ n.primeFactors := successor h m51673 (by norm_num : Nat.Prime 3691) (by decide) (ordinary_edge h uniq m51673 (by decide) (by decide) (by decide : 3691 ∣ 51673+1))
    have m71 : 71 ∈ n.primeFactors := successor h m3691 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h uniq m3691 (by decide) (by decide) (by decide : 71 ∣ 3691+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m71 (by decide) (by decide) (by decide : 3^2 ∣ 71+1)).trans (single_dvd h m71)
  · have m14170964957 : 14170964957 ∈ n.primeFactors := successor h m2 lucas_14170964957 (by decide) (bin_edge factor ou (by decide +kernel : 14170964957 ∣ 2^(2*2161)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m14170964957 (by decide) (by decide) (by decide : 3^2 ∣ 14170964957+1)).trans (single_dvd h m14170964957)
  · have m27277 : 27277 ∈ n.primeFactors := successor h m2 lucas_27277 (by decide) (bin_edge factor ou (by decide +kernel : 27277 ∣ 2^(2*2273)+1))
    have m593 : 593 ∈ n.primeFactors := successor h m27277 (by norm_num : Nat.Prime 593) (by decide) (ordinary_edge h uniq m27277 (by decide) (by decide) (by decide : 593 ∣ 27277+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m593 (by decide) (by decide) (by decide : 3^2 ∣ 593+1)).trans (single_dvd h m593)
  · have m164233 : 164233 ∈ n.primeFactors := successor h m2 lucas_164233 (by decide) (bin_edge factor ou (by decide +kernel : 164233 ∣ 2^(2*2281)+1))
    have m11731 : 11731 ∈ n.primeFactors := successor h m164233 (by norm_num : Nat.Prime 11731) (by decide) (ordinary_edge h uniq m164233 (by decide) (by decide) (by decide : 11731 ∣ 164233+1))
    apply no_square uniq (by norm_num : Nat.Prime 7) (by decide) (by decide)
    exact double_edge h m164233 m11731 (by decide) (ordinary_edge h uniq m164233 (by decide) (by decide) (by decide : 7 ∣ 164233+1)) (ordinary_edge h uniq m11731 (by decide) (by decide) (by decide : 7 ∣ 11731+1))
  · have m275641 : 275641 ∈ n.primeFactors := successor h m2 lucas_275641 (by decide) (bin_edge factor ou (by decide +kernel : 275641 ∣ 2^(2*2297)+1))
    have m283 : 283 ∈ n.primeFactors := successor h m275641 (by norm_num : Nat.Prime 283) (by decide) (ordinary_edge h uniq m275641 (by decide) (by decide) (by decide : 283 ∣ 275641+1))
    have m71 : 71 ∈ n.primeFactors := successor h m283 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h uniq m283 (by decide) (by decide) (by decide : 71 ∣ 283+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m71 (by decide) (by decide) (by decide : 3^2 ∣ 71+1)).trans (single_dvd h m71)
  · have m237701 : 237701 ∈ n.primeFactors := successor h m2 lucas_237701 (by decide) (bin_edge factor ou (by decide +kernel : 237701 ∣ 2^(2*2377)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2377)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m237701 m5 (by decide) (ordinary_edge h uniq m237701 (by decide) (by decide) (by decide : 3 ∣ 237701+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m20464937 : 20464937 ∈ n.primeFactors := successor h m2 lucas_20464937 (by decide) (bin_edge factor ou (by decide +kernel : 20464937 ∣ 2^(2*2393)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m20464937 (by decide) (by decide) (by decide : 3^2 ∣ 20464937+1)).trans (single_dvd h m20464937)
  · have m48341 : 48341 ∈ n.primeFactors := successor h m2 lucas_48341 (by decide) (bin_edge factor ou (by decide +kernel : 48341 ∣ 2^(2*2417)+1))
    have m1151 : 1151 ∈ n.primeFactors := successor h m48341 lucas_1151 (by decide) (ordinary_edge h uniq m48341 (by decide) (by decide) (by decide : 1151 ∣ 48341+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1151 (by decide) (by decide) (by decide : 3^2 ∣ 1151+1)).trans (single_dvd h m1151)
  · have m380797 : 380797 ∈ n.primeFactors := successor h m2 lucas_380797 (by decide) (bin_edge factor ou (by decide +kernel : 380797 ∣ 2^(2*2441)+1))
    have m19 : 19 ∈ n.primeFactors := successor h m380797 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h uniq m380797 (by decide) (by decide) (by decide : 19 ∣ 380797+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m19 m2 (by decide) (ordinary_edge h uniq m19 (by decide) (by decide) (by decide : 5 ∣ 19+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2441)+1))
  · have m4540429 : 4540429 ∈ n.primeFactors := successor h m2 lucas_4540429 (by decide) (bin_edge factor ou (by decide +kernel : 4540429 ∣ 2^(2*2473)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m4540429 m2 (by decide) (ordinary_edge h uniq m4540429 (by decide) (by decide) (by decide : 5 ∣ 4540429+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2473)+1))
  · have m32581404001 : 32581404001 ∈ n.primeFactors := successor h m2 lucas_32581404001 (by decide) (bin_edge factor ou (by decide +kernel : 32581404001 ∣ 2^(2*2521)+1))
    have m2617 : 2617 ∈ n.primeFactors := successor h m32581404001 lucas_2617 (by decide) (ordinary_edge h uniq m32581404001 (by decide) (by decide) (by decide : 2617 ∣ 32581404001+1))
    apply no_square uniq (by norm_num : Nat.Prime 7) (by decide) (by decide)
    exact double_edge h m32581404001 m2617 (by decide) (ordinary_edge h uniq m32581404001 (by decide) (by decide) (by decide : 7 ∣ 32581404001+1)) (ordinary_edge h uniq m2617 (by decide) (by decide) (by decide : 7 ∣ 2617+1))
  · have m19115597 : 19115597 ∈ n.primeFactors := successor h m2 lucas_19115597 (by decide) (bin_edge factor ou (by decide +kernel : 19115597 ∣ 2^(2*2593)+1))
    have m89 : 89 ∈ n.primeFactors := successor h m19115597 (by norm_num : Nat.Prime 89) (by decide) (ordinary_edge h uniq m19115597 (by decide) (by decide) (by decide : 89 ∣ 19115597+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m89 (by decide) (by decide) (by decide : 3^2 ∣ 89+1)).trans (single_dvd h m89)
  · have m52181 : 52181 ∈ n.primeFactors := successor h m2 lucas_52181 (by decide) (bin_edge factor ou (by decide +kernel : 52181 ∣ 2^(2*2609)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m52181 (by decide) (by decide) (by decide : 3^2 ∣ 52181+1)).trans (single_dvd h m52181)
  · have m73277 : 73277 ∈ n.primeFactors := successor h m2 lucas_73277 (by decide) (bin_edge factor ou (by decide +kernel : 73277 ∣ 2^(2*2617)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m73277 (by decide) (by decide) (by decide : 3^2 ∣ 73277+1)).trans (single_dvd h m73277)
  · have m4202269 : 4202269 ∈ n.primeFactors := successor h m2 lucas_4202269 (by decide) (bin_edge factor ou (by decide +kernel : 4202269 ∣ 2^(2*2633)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m4202269 m2 (by decide) (ordinary_edge h uniq m4202269 (by decide) (by decide) (by decide : 5 ∣ 4202269+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2633)+1))
  · have m548557 : 548557 ∈ n.primeFactors := successor h m2 lucas_548557 (by decide) (bin_edge factor ou (by decide +kernel : 548557 ∣ 2^(2*2689)+1))
    have m157 : 157 ∈ n.primeFactors := successor h m548557 (by norm_num : Nat.Prime 157) (by decide) (ordinary_edge h uniq m548557 (by decide) (by decide) (by decide : 157 ∣ 548557+1))
    have m79 : 79 ∈ n.primeFactors := successor h m157 (by norm_num : Nat.Prime 79) (by decide) (ordinary_edge h uniq m157 (by decide) (by decide) (by decide : 79 ∣ 157+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m79 m2 (by decide) (ordinary_edge h uniq m79 (by decide) (by decide) (by decide : 5 ∣ 79+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2689)+1))
  · have m10853 : 10853 ∈ n.primeFactors := successor h m2 lucas_10853 (by decide) (bin_edge factor ou (by decide +kernel : 10853 ∣ 2^(2*2713)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m10853 (by decide) (by decide) (by decide : 3^2 ∣ 10853+1)).trans (single_dvd h m10853)
  · have m54581 : 54581 ∈ n.primeFactors := successor h m2 lucas_54581 (by decide) (bin_edge factor ou (by decide +kernel : 54581 ∣ 2^(2*2729)+1))
    have m827 : 827 ∈ n.primeFactors := successor h m54581 (by norm_num : Nat.Prime 827) (by decide) (ordinary_edge h uniq m54581 (by decide) (by decide) (by decide : 827 ∣ 54581+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m827 (by decide) (by decide) (by decide : 3^2 ∣ 827+1)).trans (single_dvd h m827)
  · have m99109 : 99109 ∈ n.primeFactors := successor h m2 lucas_99109 (by decide) (bin_edge factor ou (by decide +kernel : 99109 ∣ 2^(2*2753)+1))
    have m17 : 17 ∈ n.primeFactors := successor h m99109 (by norm_num : Nat.Prime 17) (by decide) (ordinary_edge h uniq m99109 (by decide) (by decide) (by decide : 17 ∣ 99109+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m17 (by decide) (by decide) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17)
  · have m2288249 : 2288249 ∈ n.primeFactors := successor h m2 lucas_2288249 (by decide) (bin_edge factor ou (by decide +kernel : 2288249 ∣ 2^(2*2777)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m2288249 (by decide) (by decide) (by decide : 3^2 ∣ 2288249+1)).trans (single_dvd h m2288249)
  · have m22409 : 22409 ∈ n.primeFactors := successor h m2 lucas_22409 (by decide) (bin_edge factor ou (by decide +kernel : 22409 ∣ 2^(2*2801)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m22409 (by decide) (by decide) (by decide : 3^2 ∣ 22409+1)).trans (single_dvd h m22409)
  · have m45329 : 45329 ∈ n.primeFactors := successor h m2 lucas_45329 (by decide) (bin_edge factor ou (by decide +kernel : 45329 ∣ 2^(2*2833)+1))
    have m1511 : 1511 ∈ n.primeFactors := successor h m45329 lucas_1511 (by decide) (ordinary_edge h uniq m45329 (by decide) (by decide) (by decide : 1511 ∣ 45329+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1511 (by decide) (by decide) (by decide : 3^2 ∣ 1511+1)).trans (single_dvd h m1511)
  · have m1279937 : 1279937 ∈ n.primeFactors := successor h m2 lucas_1279937 (by decide) (bin_edge factor ou (by decide +kernel : 1279937 ∣ 2^(2*2857)+1))
    apply no_square uniq (by norm_num : Nat.Prime 11) (by decide) (by decide)
    exact (ordinary_edge h uniq m1279937 (by decide) (by decide) (by decide : 11^2 ∣ 1279937+1)).trans (single_dvd h m1279937)
  · have m1814386872997138213 : 1814386872997138213 ∈ n.primeFactors := successor h m2 lucas_1814386872997138213 (by decide) (bin_edge factor ou (by decide +kernel : 1814386872997138213 ∣ 2^(2*2897)+1))
    have m1063 : 1063 ∈ n.primeFactors := successor h m1814386872997138213 lucas_1063 (by decide) (ordinary_edge h uniq m1814386872997138213 (by decide) (by decide) (by decide : 1063 ∣ 1814386872997138213+1))
    have m19 : 19 ∈ n.primeFactors := successor h m1063 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h uniq m1063 (by decide) (by decide) (by decide : 19 ∣ 1063+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m2 m19 (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*2897)+1)) (ordinary_edge h uniq m19 (by decide) (by decide) (by decide : 5 ∣ 19+1))
  · have m11813 : 11813 ∈ n.primeFactors := successor h m2 lucas_11813 (by decide) (bin_edge factor ou (by decide +kernel : 11813 ∣ 2^(2*2953)+1))
    have m179 : 179 ∈ n.primeFactors := successor h m11813 (by norm_num : Nat.Prime 179) (by decide) (ordinary_edge h uniq m11813 (by decide) (by decide) (by decide : 179 ∣ 11813+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m179 (by decide) (by decide) (by decide : 3^2 ∣ 179+1)).trans (single_dvd h m179)
  · have m23753 : 23753 ∈ n.primeFactors := successor h m2 lucas_23753 (by decide) (bin_edge factor ou (by decide +kernel : 23753 ∣ 2^(2*2969)+1))
    have m107 : 107 ∈ n.primeFactors := successor h m23753 (by norm_num : Nat.Prime 107) (by decide) (ordinary_edge h uniq m23753 (by decide) (by decide) (by decide : 107 ∣ 23753+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m107 (by decide) (by decide) (by decide : 3^2 ∣ 107+1)).trans (single_dvd h m107)
  · have m48017 : 48017 ∈ n.primeFactors := successor h m2 lucas_48017 (by decide) (bin_edge factor ou (by decide +kernel : 48017 ∣ 2^(2*3001)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3001)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m48017 m5 (by decide) (ordinary_edge h uniq m48017 (by decide) (by decide) (by decide : 3 ∣ 48017+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m27355152184604175317 : 27355152184604175317 ∈ n.primeFactors := successor h m2 lucas_27355152184604175317 (by decide) (bin_edge factor ou (by decide +kernel : 27355152184604175317 ∣ 2^(2*3041)+1))
    have m17 : 17 ∈ n.primeFactors := successor h m27355152184604175317 (by norm_num : Nat.Prime 17) (by decide) (ordinary_edge h uniq m27355152184604175317 (by decide) (by decide) (by decide : 17 ∣ 27355152184604175317+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m17 (by decide) (by decide) (by decide : 3^2 ∣ 17+1)).trans (single_dvd h m17)
  · have m12197 : 12197 ∈ n.primeFactors := successor h m2 lucas_12197 (by decide) (bin_edge factor ou (by decide +kernel : 12197 ∣ 2^(2*3049)+1))
    have m107 : 107 ∈ n.primeFactors := successor h m12197 (by norm_num : Nat.Prime 107) (by decide) (ordinary_edge h uniq m12197 (by decide) (by decide) (by decide : 107 ∣ 12197+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m107 (by decide) (by decide) (by decide : 3^2 ∣ 107+1)).trans (single_dvd h m107)
  · have m17273689 : 17273689 ∈ n.primeFactors := successor h m2 lucas_17273689 (by decide) (bin_edge factor ou (by decide +kernel : 17273689 ∣ 2^(2*3089)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m17273689 m2 (by decide) (ordinary_edge h uniq m17273689 (by decide) (by decide) (by decide : 5 ∣ 17273689+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3089)+1))
  · have m162293 : 162293 ∈ n.primeFactors := successor h m2 lucas_162293 (by decide) (bin_edge factor ou (by decide +kernel : 162293 ∣ 2^(2*3121)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3121)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m162293 m5 (by decide) (ordinary_edge h uniq m162293 (by decide) (by decide) (by decide : 3 ∣ 162293+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m25097 : 25097 ∈ n.primeFactors := successor h m2 lucas_25097 (by decide) (bin_edge factor ou (by decide +kernel : 25097 ∣ 2^(2*3137)+1))
    have m89 : 89 ∈ n.primeFactors := successor h m25097 (by norm_num : Nat.Prime 89) (by decide) (ordinary_edge h uniq m25097 (by decide) (by decide) (by decide : 89 ∣ 25097+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m89 (by decide) (by decide) (by decide : 3^2 ∣ 89+1)).trans (single_dvd h m89)
  · have m126761 : 126761 ∈ n.primeFactors := successor h m2 lucas_126761 (by decide) (bin_edge factor ou (by decide +kernel : 126761 ∣ 2^(2*3169)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3169)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m126761 m5 (by decide) (ordinary_edge h uniq m126761 (by decide) (by decide) (by decide : 3 ∣ 126761+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m77017 : 77017 ∈ n.primeFactors := successor h m2 lucas_77017 (by decide) (bin_edge factor ou (by decide +kernel : 77017 ∣ 2^(2*3209)+1))
    have m397 : 397 ∈ n.primeFactors := successor h m77017 (by norm_num : Nat.Prime 397) (by decide) (ordinary_edge h uniq m77017 (by decide) (by decide) (by decide : 397 ∣ 77017+1))
    have m199 : 199 ∈ n.primeFactors := successor h m397 (by norm_num : Nat.Prime 199) (by decide) (ordinary_edge h uniq m397 (by decide) (by decide) (by decide : 199 ∣ 397+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m199 (by decide) (by decide) (by decide : 5^2 ∣ 199+1)).trans (single_dvd h m199)
  · have m4163542550985749 : 4163542550985749 ∈ n.primeFactors := successor h m2 lucas_4163542550985749 (by decide) (bin_edge factor ou (by decide +kernel : 4163542550985749 ∣ 2^(2*3217)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m4163542550985749 (by decide) (by decide) (by decide : 5^2 ∣ 4163542550985749+1)).trans (single_dvd h m4163542550985749)
  · have m860772989 : 860772989 ∈ n.primeFactors := successor h m2 lucas_860772989 (by decide) (bin_edge factor ou (by decide +kernel : 860772989 ∣ 2^(2*3257)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m860772989 m2 (by decide) (ordinary_edge h uniq m860772989 (by decide) (by decide) (by decide : 5 ∣ 860772989+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3257)+1))
  · have m6692261 : 6692261 ∈ n.primeFactors := successor h m2 lucas_6692261 (by decide) (bin_edge factor ou (by decide +kernel : 6692261 ∣ 2^(2*3313)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3313)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m6692261 m5 (by decide) (ordinary_edge h uniq m6692261 (by decide) (by decide) (by decide : 3 ∣ 6692261+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m199741 : 199741 ∈ n.primeFactors := successor h m2 lucas_199741 (by decide) (bin_edge factor ou (by decide +kernel : 199741 ∣ 2^(2*3329)+1))
    have m99871 : 99871 ∈ n.primeFactors := successor h m199741 lucas_99871 (by decide) (ordinary_edge h uniq m199741 (by decide) (by decide) (by decide : 99871 ∣ 199741+1))
    have m3121 : 3121 ∈ n.primeFactors := successor h m99871 lucas_3121 (by decide) (ordinary_edge h uniq m99871 (by decide) (by decide) (by decide : 3121 ∣ 99871+1))
    have m223 : 223 ∈ n.primeFactors := successor h m3121 (by norm_num : Nat.Prime 223) (by decide) (ordinary_edge h uniq m3121 (by decide) (by decide) (by decide : 223 ∣ 3121+1))
    apply no_square uniq (by norm_num : Nat.Prime 7) (by decide) (by decide)
    exact double_edge h m3121 m223 (by decide) (ordinary_edge h uniq m3121 (by decide) (by decide) (by decide : 7 ∣ 3121+1)) (ordinary_edge h uniq m223 (by decide) (by decide) (by decide : 7 ∣ 223+1))
  · have m148784749 : 148784749 ∈ n.primeFactors := successor h m2 lucas_148784749 (by decide) (bin_edge factor ou (by decide +kernel : 148784749 ∣ 2^(2*3361)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m148784749 (by decide) (by decide) (by decide : 5^2 ∣ 148784749+1)).trans (single_dvd h m148784749)
  · have m94046224813 : 94046224813 ∈ n.primeFactors := successor h m2 lucas_94046224813 (by decide) (bin_edge factor ou (by decide +kernel : 94046224813 ∣ 2^(2*3433)+1))
    have m1259 : 1259 ∈ n.primeFactors := successor h m94046224813 lucas_1259 (by decide) (ordinary_edge h uniq m94046224813 (by decide) (by decide) (by decide : 1259 ∣ 94046224813+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m1259 (by decide) (by decide) (by decide : 3^2 ∣ 1259+1)).trans (single_dvd h m1259)
  · have m41389 : 41389 ∈ n.primeFactors := successor h m2 lucas_41389 (by decide) (bin_edge factor ou (by decide +kernel : 41389 ∣ 2^(2*3449)+1))
    have m4139 : 4139 ∈ n.primeFactors := successor h m41389 lucas_4139 (by decide) (ordinary_edge h uniq m41389 (by decide) (by decide) (by decide : 4139 ∣ 41389+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m4139 (by decide) (by decide) (by decide : 3^2 ∣ 4139+1)).trans (single_dvd h m4139)
  · have m13829 : 13829 ∈ n.primeFactors := successor h m2 lucas_13829 (by decide) (bin_edge factor ou (by decide +kernel : 13829 ∣ 2^(2*3457)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m13829 m2 (by decide) (ordinary_edge h uniq m13829 (by decide) (by decide) (by decide : 5 ∣ 13829+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3457)+1))
  · have m84697 : 84697 ∈ n.primeFactors := successor h m2 lucas_84697 (by decide) (bin_edge factor ou (by decide +kernel : 84697 ∣ 2^(2*3529)+1))
    have m42349 : 42349 ∈ n.primeFactors := successor h m84697 lucas_42349 (by decide) (ordinary_edge h uniq m84697 (by decide) (by decide) (by decide : 42349 ∣ 84697+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m42349 (by decide) (by decide) (by decide : 5^2 ∣ 42349+1)).trans (single_dvd h m42349)
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3593)+1))
    have m71861 : 71861 ∈ n.primeFactors := successor h m2 lucas_71861 (by decide) (bin_edge factor ou (by decide +kernel : 71861 ∣ 2^(2*3593)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m71861 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m71861 (by decide) (by decide) (by decide : 3 ∣ 71861+1))
  · have m68415036481349 : 68415036481349 ∈ n.primeFactors := successor h m2 lucas_68415036481349 (by decide) (bin_edge factor ou (by decide +kernel : 68415036481349 ∣ 2^(2*3617)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m68415036481349 (by decide) (by decide) (by decide : 3^2 ∣ 68415036481349+1)).trans (single_dvd h m68415036481349)
  · have m187469921 : 187469921 ∈ n.primeFactors := successor h m2 lucas_187469921 (by decide) (bin_edge factor ou (by decide +kernel : 187469921 ∣ 2^(2*3673)+1))
    have m179 : 179 ∈ n.primeFactors := successor h m187469921 (by norm_num : Nat.Prime 179) (by decide) (ordinary_edge h uniq m187469921 (by decide) (by decide) (by decide : 179 ∣ 187469921+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m179 (by decide) (by decide) (by decide : 3^2 ∣ 179+1)).trans (single_dvd h m179)
  · have m621097 : 621097 ∈ n.primeFactors := successor h m2 lucas_621097 (by decide) (bin_edge factor ou (by decide +kernel : 621097 ∣ 2^(2*3697)+1))
    have m79 : 79 ∈ n.primeFactors := successor h m621097 (by norm_num : Nat.Prime 79) (by decide) (ordinary_edge h uniq m621097 (by decide) (by decide) (by decide : 79 ∣ 621097+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m79 m2 (by decide) (ordinary_edge h uniq m79 (by decide) (by decide) (by decide : 5 ∣ 79+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3697)+1))
  · have m15077 : 15077 ∈ n.primeFactors := successor h m2 lucas_15077 (by decide) (bin_edge factor ou (by decide +kernel : 15077 ∣ 2^(2*3769)+1))
    have m359 : 359 ∈ n.primeFactors := successor h m15077 (by norm_num : Nat.Prime 359) (by decide) (ordinary_edge h uniq m15077 (by decide) (by decide) (by decide : 359 ∣ 15077+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m359 (by decide) (by decide) (by decide : 3^2 ∣ 359+1)).trans (single_dvd h m359)
  · have m15173 : 15173 ∈ n.primeFactors := successor h m2 lucas_15173 (by decide) (bin_edge factor ou (by decide +kernel : 15173 ∣ 2^(2*3793)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m15173 (by decide) (by decide) (by decide : 3^2 ∣ 15173+1)).trans (single_dvd h m15173)
  · have m20360897 : 20360897 ∈ n.primeFactors := successor h m2 lucas_20360897 (by decide) (bin_edge factor ou (by decide +kernel : 20360897 ∣ 2^(2*3833)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m20360897 (by decide) (by decide) (by decide : 3^2 ∣ 20360897+1)).trans (single_dvd h m20360897)
  · have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3881)+1))
    have m124193 : 124193 ∈ n.primeFactors := successor h m2 lucas_124193 (by decide) (bin_edge factor ou (by decide +kernel : 124193 ∣ 2^(2*3881)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m5 m124193 (by decide) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h uniq m124193 (by decide) (by decide) (by decide : 3 ∣ 124193+1))
  · have m108893 : 108893 ∈ n.primeFactors := successor h m2 lucas_108893 (by decide) (bin_edge factor ou (by decide +kernel : 108893 ∣ 2^(2*3889)+1))
    have m18149 : 18149 ∈ n.primeFactors := successor h m108893 lucas_18149 (by decide) (ordinary_edge h uniq m108893 (by decide) (by decide) (by decide : 18149 ∣ 108893+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact (ordinary_edge h uniq m18149 (by decide) (by decide) (by decide : 5^2 ∣ 18149+1)).trans (single_dvd h m18149)
  · have m181079753 : 181079753 ∈ n.primeFactors := successor h m2 lucas_181079753 (by decide) (bin_edge factor ou (by decide +kernel : 181079753 ∣ 2^(2*3929)+1))
    have m5 : 5 ∈ n.primeFactors := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*3929)+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact double_edge h m181079753 m5 (by decide) (ordinary_edge h uniq m181079753 (by decide) (by decide) (by decide : 3 ∣ 181079753+1)) (ordinary_edge h uniq m5 (by decide) (by decide) (by decide : 3 ∣ 5+1))
  · have m4113029 : 4113029 ∈ n.primeFactors := successor h m2 lucas_4113029 (by decide) (bin_edge factor ou (by decide +kernel : 4113029 ∣ 2^(2*4001)+1))
    have m71 : 71 ∈ n.primeFactors := successor h m4113029 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h uniq m4113029 (by decide) (by decide) (by decide : 71 ∣ 4113029+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m71 (by decide) (by decide) (by decide : 3^2 ∣ 71+1)).trans (single_dvd h m71)
  · have m48589 : 48589 ∈ n.primeFactors := successor h m2 lucas_48589 (by decide) (bin_edge factor ou (by decide +kernel : 48589 ∣ 2^(2*4049)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m48589 m2 (by decide) (ordinary_edge h uniq m48589 (by decide) (by decide) (by decide : 5 ∣ 48589+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*4049)+1))
  · have m16229 : 16229 ∈ n.primeFactors := successor h m2 lucas_16229 (by decide) (bin_edge factor ou (by decide +kernel : 16229 ∣ 2^(2*4057)+1))
    apply no_square uniq (by norm_num : Nat.Prime 5) (by decide) (by decide)
    exact double_edge h m16229 m2 (by decide) (ordinary_edge h uniq m16229 (by decide) (by decide) (by decide : 5 ∣ 16229+1)) (bin_edge factor ou (by decide +kernel : 5 ∣ 2^(2*4057)+1))
  · have m244381 : 244381 ∈ n.primeFactors := successor h m2 lucas_244381 (by decide) (bin_edge factor ou (by decide +kernel : 244381 ∣ 2^(2*4073)+1))
    have m71 : 71 ∈ n.primeFactors := successor h m244381 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h uniq m244381 (by decide) (by decide) (by decide : 71 ∣ 244381+1))
    apply no_square uniq (by norm_num : Nat.Prime 3) (by decide) (by decide)
    exact (ordinary_edge h uniq m71 (by decide) (by decide) (by decide : 3^2 ∣ 71+1)).trans (single_dvd h m71)

set_option maxRecDepth 20000 in
/-- The 131 certified primes are excluded for every odd half-exponent when the repeated odd primes lie in the four-element set. -/
theorem excludes_unconditional {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) {p : ℕ} (hp : p ∈ forbidden) : ¬p ∣ m := by
  rintro ⟨u, hm⟩
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (p*u) by rwa [← hm])).2
  have mpos : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have vm : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)
  have factor : n.factorization 2 = (2*p)*u := by rw [vm, hm, Nat.mul_assoc]
  exact impossible h uniq factor ou (mem_pf h.2.ne' Nat.prime_two div2)
    hp

set_option maxRecDepth 20000 in
/-- The 131 certified primes are excluded when every repeated odd prime lies in the four-element set. -/
theorem excludes_four {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) {p : ℕ} (hp : p ∈ forbidden) : ¬p ∣ m :=
  (fun (_ : 13 ∣ n) => excludes_unconditional h uniq binary om hp) hn13

set_option maxRecDepth 20000 in
/-- None of the certified primes divides an admissible odd half-exponent. -/
theorem excludes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) {p : ℕ} (hp : p ∈ forbidden) : ¬p ∣ m :=
  excludes_four h (fun x hx h2 hs => Or.inr (Or.inr (Or.inl ((uniq x).mp ⟨hx, h2, hs⟩))))
    hn13 binary om hp

set_option maxRecDepth 20000 in
/-- One proper divisor for each composite in the progression 8k+1 below 4097.
Zero marks either 1 or an entry resolved by the prime table. -/
private def factors : Array ℕ := #[0,3,0,5,3,0,7,3,5,0,3,0,0,3,0,11,3,0,5,3,7,13,3,5,0,3,11,7,3,0,0,3,0,5,3,0,17,3,5,0,3,7,0,3,0,19,3,13,5,3,0,0,3,5,0,3,0,0,3,11,13,3,7,5,3,0,23,3,5,7,3,0,0,3,0,0,3,0,5,3,0,11,3,5,0,3,13,17,3,23,7,3,11,5,3,0,0,3,5,13,3,0,19,3,7,29,3,0,5,3,0,7,3,5,11,3,0,0,3,0,31,3,0,5,3,7,0,3,5,0,3,0,7,3,29,23,3,0,5,3,19,0,3,5,0,3,7,11,3,0,0,3,0,5,3,17,0,3,5,19,3,0,0,3,13,0,3,7,5,3,0,37,3,5,7,3,0,13,3,0,11,3,31,5,3,0,0,3,5,17,3,11,29,3,0,7,3,19,5,3,0,0,3,5,23,3,17,0,3,7,41,3,0,5,3,0,7,3,5,0,3,29,0,3,11,0,3,23,5,3,7,43,3,5,0,3,0,7,3,0,17,3,13,5,3,37,11,3,5,0,3,7,0,3,19,13,3,11,5,3,0,0,3,5,0,3,0,0,3,0,0,3,7,5,3,31,47,3,5,7,3,13,37,3,0,0,3,0,5,3,11,17,3,5,13,3,23,0,3,0,7,3,0,5,3,0,31,3,5,0,3,19,11,3,7,0,3,43,5,3,13,7,3,5,0,3,0,0,3,0,19,3,0,5,3,7,0,3,5,0,3,0,7,3,0,11,3,0,5,3,0,53,3,5,0,3,7,0,3,13,43,3,0,5,3,23,29,3,5,0,3,0,13,3,41,0,3,7,5,3,0,0,3,5,7,3,0,19,3,11,0,3,0,5,3,29,0,3,5,31,3,0,0,3,53,7,3,0,5,3,17,11,3,5,0,3,0,47,3,7,0,3,11,5,3,19,7,3,5,0,3,0,0,3,23,59,3,13,5,3,7,0,3,5,11,3,43,7,3,0,13,3,0,5,3,11,41,3,5,0,3,7,0,3,47,61,3,37,5,3,0,0,3,5,0,3,13,11,3,0,23,3,7,5,3,0,0,3,5,7,3,0,31,3,59,17,3,41,5,3,0,19,3,5,37,3,0,0,3,0,7,3]
set_option maxRecDepth 20000 in
private def verified (k : ℕ) : Bool :=
  let p := 8*k+1
  let d := factors[k]?.getD 0
  decide ((2 ≤ d ∧ d < p ∧ p % d = 0) ∨ p = 1 ∨ p ∈ forbidden ∨ p = 2657 ∨ p = 3761)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem all_rows : (List.range 512).all verified = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem covered_residues : ∀ j : Fin 4097, j.val.Prime → j.val % 8 = 1 →
    j.val ∈ forbidden ∨ j.val = 2657 ∨ j.val = 3761 := by
  intro j hp res
  let k := j.val/8
  let d := factors[k]?.getD 0
  have bound := j.isLt
  have hk : k < 512 := by dsimp [k]; omega
  have eqn : 8*k+1 = j.val := by dsimp [k]; omega
  have hr := List.all_eq_true.mp all_rows k (List.mem_range.mpr hk)
  change decide ((2 ≤ d ∧ d < 8*k+1 ∧ (8*k+1) % d = 0) ∨ 8*k+1 = 1 ∨
    8*k+1 ∈ forbidden ∨ 8*k+1 = 2657 ∨ 8*k+1 = 3761) = true at hr
  have cases := of_decide_eq_true hr
  rw [eqn] at cases
  rcases cases with ⟨hd, lt, hm⟩ | one | rest
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
  · have := hp.two_le
    omega
  · exact rest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- All odd half-exponents have at most these two possible small prime divisors in the 1 mod 8 progression. -/
theorem finite_alternatives_unconditional {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (le : p ≤ 4096) (res : p % 8 = 1) : p = 2657 ∨ p = 3761 := by
  rcases covered_residues ⟨p, by omega⟩ hp res with mem | rest
  · exact (excludes_unconditional h uniq binary om mem hd).elim
  · exact rest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The four-prime support condition leaves only two possible divisors in this progression through 4096. -/
theorem finite_alternatives_four {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (le : p ≤ 4096) (res : p % 8 = 1) : p = 2657 ∨ p = 3761 := by
  rcases covered_residues ⟨p, by omega⟩ hp res with mem | rest
  · exact (excludes_four h uniq hn13 binary om mem hd).elim
  · exact rest

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The only prime divisors 1 modulo 8 that remain through 4096. -/
theorem finite_alternatives {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)
    (le : p ≤ 4096) (res : p % 8 = 1) : p = 2657 ∨ p = 3761 := by
  rcases covered_residues ⟨p, by omega⟩ hp res with mem | rest
  · exact (excludes h uniq hn13 binary om mem hd).elim
  · exact rest

end BinaryLeastPrime53

namespace BinaryResidualFiniteBound

open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd)

/-- The binary component at an odd multiple of six supplies 65. -/
theorem sixty_five_dvd_of_three {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) (three : 3 ∣ m) : 65 ∣ n := by
  obtain ⟨u, hu⟩ := three
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (3*u) by rwa [← hu])).2
  have pos : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)
  have binaryComponent := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at binaryComponent
  have hf : n.factorization 2 = 6*u := by omega
  have lift := Odd.nat_add_dvd_pow_add_pow (2^6 : ℕ) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact odd_dvd (by decide : Nat.Coprime 65 2)
    (((by decide : 65 ∣ 2^6+1).trans lift).trans binaryComponent)

/-- In particular the 13-divisibility used by the finite path table is automatic. -/
theorem thirteen_dvd_of_three {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) (three : 3 ∣ m) : 13 ∣ n :=
  (by decide : 13 ∣ 65).trans (sixty_five_dvd_of_three h binary om three)

/-- When 3 divides the odd half of the binary exponent, all 133 primes up to
4096 which are 1 modulo 8 are impossible as its divisors on the 53/13 branch. -/
theorem prime_gt_4096 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p := by
  by_contra! le
  obtain ⟨left, right⟩ := BinaryResidualTripleExclusions.exclusions h
    (fun _ hq h2 hs => (uniq _).mp ⟨hq, h2, hs⟩)
    ((Nat.factorization_def n Nat.prime_two).trans binary) om
  rcases BinaryLeastPrime53.finite_alternatives h uniq hn13 binary om hp hd le res with rfl | rfl
  · exact left ((by decide : Nat.Coprime 3 2657).mul_dvd_of_dvd_of_dvd three hd)
  · exact right ((by decide : Nat.Coprime 3 3761).mul_dvd_of_dvd_of_dvd three hd)

/-- When 53 is the only repeated odd prime, every prime divisor of the odd
half-exponent that is 1 modulo 8 exceeds 4096 if 3 divides the half-exponent. -/
theorem prime_gt_4096_of_three {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p :=
  prime_gt_4096 h uniq
    (thirteen_dvd_of_three h ((Nat.factorization_def n Nat.prime_two).trans binary) om three)
    binary om three hp hd res

end BinaryResidualFiniteBound

namespace BinaryFourPrimeFiniteBound

/-- If every repeated odd prime is 23, 41, 53 or 97, and three divides the
odd half-exponent at two, each of its prime divisors congruent to one modulo
eight exceeds 4096. Several of the four primes may be repeated. -/
theorem prime_gt_4096 {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → BinaryLeastPrime53.IsExceptional q)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (three : 3 ∣ m)
    (hp : p.Prime) (hd : p ∣ m) (res : p % 8 = 1) : 4096 < p := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have hn13 := BinaryResidualFiniteBound.thirteen_dvd_of_three h hb om three
  by_contra! le
  rcases BinaryLeastPrime53.finite_alternatives_four h uniq hn13 binary om hp hd le res with rfl | rfl
  · exact BinaryResidualTripleExclusions.excludes_7971_of_support
      (S := BinaryLeastPrime53.IsExceptional) h uniq hb om (by decide)
      ((by decide : Nat.Coprime 3 2657).mul_dvd_of_dvd_of_dvd three hd)
  · exact BinaryResidualTripleExclusions.excludes_11283_of_support
      (S := BinaryLeastPrime53.IsExceptional) h uniq hb om (by decide)
      ((by decide : Nat.Coprime 3 3761).mul_dvd_of_dvd_of_dvd three hd)

end BinaryFourPrimeFiniteBound


namespace BinaryResidualMultiplicities

open Ancestors.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1 (mem_pf odd_dvd single_dvd pair_dvd)

private abbrev Supported (n : ℕ) (S : ℕ → Prop) := ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → S q
private abbrev C (n q : ℕ) := 1 + q ^ n.factorization q

private theorem simple {n q : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (mem : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q) :
    n.factorization q = 1 := by
  have pr := Nat.prime_of_mem_primeFactors mem
  have pos := (pr.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors mem)
  by_contra ne
  exact qz (only q pr q2 ((pr.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))

private theorem source {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (dm : d ∣ m)
    (pq : q.Prime) (q2 : q ≠ 2) (seed : q ∣ 2^(2*d)+1) : q ∈ n.primeFactors := by
  obtain ⟨u, eq⟩ := dm
  have ou : Odd u := (Nat.odd_mul.mp (show Odd (d*u) by rwa [← eq])).2
  have positive : 0 < m := by obtain ⟨v, hv⟩ := om; omega
  have hf : n.factorization 2 = (2*d)*u := by
    rw [hb, eq, Nat.mul_assoc]
  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by
    rw [hb]
    omega)
  have value := single_dvd h (mem_pf h.2.ne' Nat.prime_two div2)
  rw [Nat.add_comm 1] at value
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*d)) 1 ou
  rw [one_pow, ← pow_mul, ← hf] at lift
  exact mem_pf h.2.ne' pq (odd_dvd ((Nat.coprime_primes pq Nat.prime_two).mpr q2)
    ((seed.trans lift).trans value))

private theorem edge {n q r : ℕ} {S : ℕ → Prop} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n S) (qm : q ∈ n.primeFactors) (q2 : q ≠ 2) (qz : ¬ S q)
    (divisor : r ∣ q+1) : r ∣ C n q := by
  simpa only [C, simple h only qm q2 qz, pow_one, Nat.add_comm 1] using divisor

private theorem collide {n q s r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (sm : s ∈ n.primeFactors) (qs : q ≠ s) (pr : r.Prime)
    (r2 : r ≠ 2) (left : r ∣ C n q) (right : r ∣ C n s) : r^2 ∣ n := by
  apply odd_dvd (((Nat.coprime_primes pr Nat.prime_two).mpr r2).pow_left 2)
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm sm qs)


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private abbrev exceptional (r : ℕ) : Prop := r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem excludes_of_seed {n m d q : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n exceptional) (hb : n.factorization 2 = 2*m) (om : Odd m)
    (pq : q.Prime) (q2 : q ≠ 2) (q5 : q ≠ 5) (ordinary : ¬ exceptional q)
    (res : 3 ∣ q+1) (seed : q ∣ 2^(2*d)+1) : ¬ d ∣ m := by
  intro hd
  have mq := source h hb om hd pq q2 seed
  have m5 : 5 ∈ n.primeFactors :=
    source (d := 1) h hb om (one_dvd m) (by norm_num : Nat.Prime 5) (by decide) (by decide)
  have sqr : 3^2 ∣ n := collide h mq m5 q5 Nat.prime_three (by decide)
    (edge h only mq q2 ordinary res)
    (edge h only m5 (by decide) (by decide : ¬ exceptional 5) (by decide))
  exact (by decide : ¬ exceptional 3) (only 3 Nat.prime_three (by decide) sqr)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime28238597 : Nat.Prime 28238597 :=
  Repeated53Levels.prime_of_lucas 28238597 2 7 [(2, 2), (2657, 2)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 2657))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime365782930109 : Nat.Prime 365782930109 :=
  Repeated53Levels.prime_of_lucas 365782930109 3 10 [(2, 2), (2657, 1), (3761, 1), (9151, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 2657)
      · exact (by norm_num : Nat.Prime 3761)
      · exact (by norm_num : Nat.Prime 9151))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
private theorem prime10579701800741 : Nat.Prime 10579701800741 :=
  Repeated53Levels.prime_of_lucas 10579701800741 3 11 [(2, 2), (5, 1), (3761, 2), (37397, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 3761)
      · exact (by norm_num : Nat.Prime 37397))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
/-- Across both residual indices, the odd binary half-exponent contains at most one prime factor counted with multiplicity. -/
theorem exclusions {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) :
    (¬ 2657^2 ∣ m) ∧ (¬ 2657*3761 ∣ m) ∧ (¬ 3761^2 ∣ m) := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  refine ⟨?_, ?_, ?_⟩
  · exact excludes_of_seed (d := 2657^2) h only hb om prime28238597
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(2657^2)) 28238597 7
        (by decide) (by decide) (by decide +kernel))
  · exact excludes_of_seed (d := 2657*3761) h only hb om prime365782930109
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(2657*3761)) 365782930109 7
        (by decide) (by decide) (by decide +kernel))
  · exact excludes_of_seed (d := 3761^2) h only hb om prime10579701800741
      (by decide) (by decide) (by decide) (by decide)
      (Repeated53Levels.dvd_pow_add_one_of_powMod 2 (2*(3761^2)) 10579701800741 7
        (by decide) (by decide) (by decide +kernel))

end BinaryResidualMultiplicities

namespace BinaryResidualCofactorProfile

/-- All divisors of the residual cofactor are 1 or 3 mod 8. Below 4097
only primes greater than 127 which are 3 modulo 8 can divide it. -/
theorem cofactor_profile {n m p k : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → r = 23 ∨ r = 41 ∨ r = 53 ∨ r = 97)
    (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : p = 2657 ∨ p = 3761) (hm : m = p*k) :
    (∀ d : ℕ, d ∣ k → d % 8 = 1 ∨ d % 8 = 3) ∧
    (∀ r : ℕ, r.Prime → r ∣ k → 127 < r ∧ (r % 8 = 3 ∨ 4096 < r)) ∧
    (padicValNat 2 n = 2*p ∨ 2*(p*131) ≤ padicValNat 2 n) := by
  have hb : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary
  have km : k ∣ m := by rw [hm]; exact dvd_mul_left k p
  have allowed : ∀ d : ℕ, d ∣ k → d % 8 = 1 ∨ d % 8 = 3 :=
    fun d hd => BinaryDivisorResidues.divisor_residue h only hb om (hd.trans km)
  refine ⟨allowed, ?_, BinaryResidualCofactorGap.residual_binary_gap h only binary om hp hm⟩
  intro r hr hd
  refine ⟨BinarySmallResidues.cofactor_prime_gt_127 h only hb om hp hm hr hd, ?_⟩
  rcases allowed r hd with one | three
  · right
    by_contra! le
    have candidates := BinaryLeastPrime53.finite_alternatives_unconditional h only binary om hr (hd.trans km) le one
    have product : p*r ∣ m := by rw [hm]; exact Nat.mul_dvd_mul_left p hd
    obtain ⟨square, mixed, square'⟩ := BinaryResidualMultiplicities.exclusions h only binary om
    rcases hp with rfl | rfl <;> rcases candidates with rfl | rfl
    · exact square (by simpa only [sq] using product)
    · exact mixed product
    · exact mixed (by simpa only [Nat.mul_comm 3761 2657] using product)
    · exact square' (by simpa only [sq] using product)
  · exact Or.inl three

end BinaryResidualCofactorProfile

namespace MixedResidual

theorem mem_pf {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (h : p ∣ n) : p ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, h, hn⟩

theorem odd_dvd {n x : ℕ} (hx : Nat.Coprime x 2) (h : x ∣ 2 * n) : x ∣ n :=
  hx.dvd_of_dvd_mul_left h

theorem single_dvd {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) :
    1 + q ^ n.factorization q ∣ 2 * n := by
  rw [← Ancestors.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hq

theorem pair_dvd {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) :
    (1 + q ^ n.factorization q) * (1 + r ^ n.factorization r) ∣ 2 * n := by
  rw [← Ancestors.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
  rwa [Finset.prod_pair hqr] at this

theorem powMod_eq (v b : ℕ) : ∀ (f e : ℕ), e < 16 ^ f →
    @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f e = b ^ e % v
  | 0, e, h => by
    have he : e = 0 := by rw [pow_zero] at h; omega
    rw [he, pow_zero]
    rfl
  | f + 1, e, h => by
    have hlt : e / 16 < 16 ^ f := by rw [pow_succ] at h; omega
    change (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % v)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % v) f (e / 16)) ^ 16 * b ^ (e % 16) % v = b ^ e % v
    rw [powMod_eq v b f (e / 16) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 16, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prime_dvd_prod_pow {q : ℕ} (hq : q.Prime) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1.Prime) → q ∣ (es.map (fun e => e.1 ^ e.2)).prod →
      ∃ e ∈ es, q = e.1
  | [], _, hd => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.ne_one
  | e :: t, hp, hd => by
    rw [List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with h1 | h2
    · exact ⟨e, List.mem_cons_self,
        (Nat.prime_dvd_prime_iff_eq hq (hp e List.mem_cons_self)).mp (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow hq t (fun a ha => hp a (List.mem_cons_of_mem _ ha)) h2
      exact ⟨x, List.mem_cons_of_mem _ hx, rfl⟩

theorem prime_of_lucas (p g fuel : ℕ) (es : List (ℕ × ℕ)) (hp2 : 2 ≤ p) (hlt : p < 16 ^ fuel)
    (hfac : p - 1 = (es.map (fun e => e.1 ^ e.2)).prod)
    (hpr : ∀ e ∈ es, e.1.Prime)
    (hferm : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
      (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel (p - 1) = 1)
    (hord : es.all (fun e =>
      @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % p)
        (fun _ ih n => (ih (n / 16)) ^ 16 * g ^ (n % 16) % p) fuel ((p - 1) / e.1) != 1) = true) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
  have hcast : ∀ e : ℕ, (g : ZMod p) ^ e = 1 ↔ g ^ e % p = 1 := fun e => by
    rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
    change g ^ e % p = 1 % p ↔ g ^ e % p = 1
    rw [h1p]
  refine lucas_primality p (g : ZMod p) ?_ ?_
  · rw [hcast, ← powMod_eq p g fuel (p - 1) (by omega)]
    exact hferm
  · intro q hq hqd
    rw [hfac] at hqd
    obtain ⟨e, he, rfl⟩ := prime_dvd_prod_pow hq es hpr hqd
    have hne := List.all_eq_true.mp hord e he
    rw [bne_iff_ne] at hne
    intro heq
    rw [hcast, ← powMod_eq p g fuel ((p - 1) / e.1) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at heq
    exact hne heq

theorem dvd_pow_add_one_of_powMod (b e q f : ℕ) (he : e < 16 ^ f) (hq : 1 ≤ q)
    (hmod : @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 1 % q)
      (fun _ ih n => (ih (n / 16)) ^ 16 * b ^ (n % 16) % q) f e = q - 1) :
    q ∣ b ^ e + 1 := by
  rw [powMod_eq q b f e he] at hmod
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
  rcases eq_or_lt_of_le hq with rfl | hgt
  · simp
  · rw [Nat.mod_eq_of_lt hgt, Nat.sub_add_cancel hq, Nat.mod_self]


abbrev component (n q : ℕ) := 1 + q ^ n.factorization q

theorem bin_edge {n p u r : ℕ} (factor : n.factorization 2 = (2*p)*u)
    (ou : Odd u) (hr : r ∣ 2^(2*p)+1) : r ∣ component n 2 := by
  have lift := Odd.nat_add_dvd_pow_add_pow (2^(2*p)) 1 ou
  rw [one_pow, ← pow_mul, ← factor] at lift
  simpa only [component, Nat.add_comm 1] using hr.trans lift

/-- The four possible repeated odd primes in the finite-index reduction. -/
abbrev IsExceptional (q : ℕ) : Prop := q = 23 ∨ q = 41 ∨ q = 53 ∨ q = 97

theorem ordinary_edge {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x) (qm : q ∈ n.primeFactors)
    (q2 : q ≠ 2) (ordinary : ¬ IsExceptional q) (divisor : r ∣ q+1) : r ∣ component n q := by
  have hq := Nat.prime_of_mem_primeFactors qm
  have positive := (hq.dvd_iff_one_le_factorization h.2.ne').mp (Nat.dvd_of_mem_primeFactors qm)
  have one : n.factorization q = 1 := by
    by_contra ne
    exact ordinary (uniq q hq q2 ((hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)))
  simpa only [component, one, pow_one, Nat.add_comm 1] using divisor

theorem successor {n q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r ≠ 2) (edge : r ∣ component n q) :
    r ∈ n.primeFactors :=
  mem_pf h.2.ne' rp (odd_dvd ((Nat.coprime_primes rp Nat.prime_two).mpr r2)
    (edge.trans (single_dvd h qm)))

theorem no_square {n r : ℕ}
    (uniq : ∀ x : ℕ, x.Prime → x ≠ 2 → x^2 ∣ n → IsExceptional x)
    (rp : r.Prime) (r2 : r ≠ 2) (ordinary : ¬ IsExceptional r) (sq : r^2 ∣ 2*n) : False :=
  ordinary (uniq r rp r2 (odd_dvd (((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2) sq))

theorem double_edge {n q z r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (qm : q ∈ n.primeFactors) (zm : z ∈ n.primeFactors) (dif : q ≠ z)
    (left : r ∣ component n q) (right : r ∣ component n z) : r^2 ∣ 2*n := by
  rw [sq]
  exact (mul_dvd_mul left right).trans (pair_dvd h qm zm dif)



theorem two_mem {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (binary : n.factorization 2 = 2*m) (om : Odd m) : 2 ∈ n.primeFactors := by
  obtain ⟨u, hu⟩ := om
  apply mem_pf h.2.ne' Nat.prime_two
  exact (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne').mpr (by omega)

theorem index_edge {n m d q : ℕ} (binary : n.factorization 2 = 2*m) (om : Odd m)
    (hd : d ∣ m) (hq : q ∣ 2^(2*d)+1) : q ∣ component n 2 := by
  obtain ⟨u, hu⟩ := hd
  apply bin_edge (u := u) (p := d) (by rw [binary, hu, Nat.mul_assoc]) _ hq
  exact (Nat.odd_mul.mp (show Odd (d*u) by rwa [← hu])).2

end MixedResidual

namespace MixedResidual

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

-- From the corresponding modulus-three lemma of the registered ancestor.
private theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega



abbrev Supported (n : ℕ) := ∀ r : ℕ, r.Prime → r ≠ 2 → r^2 ∣ n → IsExceptional r

def Excluded (d : ℕ) : Prop :=
  ∀ {n m : ℕ}, Erdos1052.IsUnitaryPerfect n → Supported n →
    n.factorization 2 = 2*m → Odd m → d ∣ m → False

/-- A divisor in the class 2 modulo 3 contains an ordinary prime in that class.
Together with the permanent supplier 5 this would force 9 to divide n. -/
theorem composite {d F : ℕ} (seed : F ∣ 2^(2*d)+1) (res : F % 3 = 2)
    (cop : Nat.Coprime F (2*5*23*41*53*97)) : Excluded d := by
  intro n m h only hb om hd
  obtain ⟨q, pq, qF, q3⟩ := o25_exists_prime_two_mod_three res
  have avoid : ¬ q ∣ 2*5*23*41*53*97 := by
    intro bad
    have hg := Nat.dvd_gcd qF bad
    rw [Nat.coprime_iff_gcd_eq_one.mp cop] at hg
    exact pq.ne_one (Nat.dvd_one.mp hg)
  have q2 : q ≠ 2 := by rintro rfl; exact avoid (by decide)
  have q5 : q ≠ 5 := by rintro rfl; exact avoid (by decide)
  have ordinary : ¬ IsExceptional q := by
    rintro (rfl | rfl | rfl | rfl) <;> exact avoid (by decide)
  have mt := two_mem h hb om
  have mq := successor h mt pq q2 (index_edge hb om hd (qF.trans seed))
  have m5 := successor h mt (by decide : Nat.Prime 5) (by decide)
    (index_edge (d := 1) hb om (one_dvd m) (by decide : 5 ∣ 2^(2*1)+1))
  exact no_square only Nat.prime_three (by decide) (by decide)
    (double_edge h mq m5 q5 (ordinary_edge h only mq q2 ordinary (by omega : 3 ∣ q+1))
      (ordinary_edge h only m5 (by decide) (by decide) (by decide)))

end MixedResidual

namespace MixedResidual


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_223 : Nat.Prime 223 :=
  prime_of_lucas 223 3 3 [(2, 1), (3, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_229 : Nat.Prime 229 :=
  prime_of_lucas 229 6 3 [(2, 2), (3, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_233 : Nat.Prime 233 :=
  prime_of_lucas 233 3 3 [(2, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_239 : Nat.Prime 239 :=
  prime_of_lucas 239 7 3 [(2, 1), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_241 : Nat.Prime 241 :=
  prime_of_lucas 241 7 3 [(2, 4), (3, 1), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_251 : Nat.Prime 251 :=
  prime_of_lucas 251 6 3 [(2, 1), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_281 : Nat.Prime 281 :=
  prime_of_lucas 281 3 3 [(2, 3), (5, 1), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_283 : Nat.Prime 283 :=
  prime_of_lucas 283 3 3 [(2, 1), (3, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_293 : Nat.Prime 293 :=
  prime_of_lucas 293 2 3 [(2, 2), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_311 : Nat.Prime 311 :=
  prime_of_lucas 311 17 3 [(2, 1), (5, 1), (31, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 31))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_331 : Nat.Prime 331 :=
  prime_of_lucas 331 3 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_359 : Nat.Prime 359 :=
  prime_of_lucas 359 7 3 [(2, 1), (179, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 179))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_367 : Nat.Prime 367 :=
  prime_of_lucas 367 6 3 [(2, 1), (3, 1), (61, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 61))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_379 : Nat.Prime 379 :=
  prime_of_lucas 379 2 3 [(2, 1), (3, 3), (7, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_409 : Nat.Prime 409 :=
  prime_of_lucas 409 21 3 [(2, 3), (3, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_433 : Nat.Prime 433 :=
  prime_of_lucas 433 5 3 [(2, 4), (3, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_439 : Nat.Prime 439 :=
  prime_of_lucas 439 15 3 [(2, 1), (3, 1), (73, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 73))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_443 : Nat.Prime 443 :=
  prime_of_lucas 443 2 3 [(2, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_479 : Nat.Prime 479 :=
  prime_of_lucas 479 13 3 [(2, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_239)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_499 : Nat.Prime 499 :=
  prime_of_lucas 499 7 3 [(2, 1), (3, 1), (83, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 83))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_503 : Nat.Prime 503 :=
  prime_of_lucas 503 5 3 [(2, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_251)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_509 : Nat.Prime 509 :=
  prime_of_lucas 509 2 3 [(2, 2), (127, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 127))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_521 : Nat.Prime 521 :=
  prime_of_lucas 521 3 3 [(2, 3), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_607 : Nat.Prime 607 :=
  prime_of_lucas 607 3 3 [(2, 1), (3, 1), (101, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 101))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_641 : Nat.Prime 641 :=
  prime_of_lucas 641 3 3 [(2, 7), (5, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_709 : Nat.Prime 709 :=
  prime_of_lucas 709 2 3 [(2, 2), (3, 1), (59, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 59))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_719 : Nat.Prime 719 :=
  prime_of_lucas 719 11 3 [(2, 1), (359, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_359)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_829 : Nat.Prime 829 :=
  prime_of_lucas 829 2 3 [(2, 2), (3, 2), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_953 : Nat.Prime 953 :=
  prime_of_lucas 953 3 3 [(2, 3), (7, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1013 : Nat.Prime 1013 :=
  prime_of_lucas 1013 3 3 [(2, 2), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1097 : Nat.Prime 1097 :=
  prime_of_lucas 1097 3 3 [(2, 3), (137, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 137))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1171 : Nat.Prime 1171 :=
  prime_of_lucas 1171 2 3 [(2, 1), (3, 2), (5, 1), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1231 : Nat.Prime 1231 :=
  prime_of_lucas 1231 3 3 [(2, 1), (3, 1), (5, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1283 : Nat.Prime 1283 :=
  prime_of_lucas 1283 2 3 [(2, 1), (641, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_641)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1289 : Nat.Prime 1289 :=
  prime_of_lucas 1289 6 3 [(2, 3), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1297 : Nat.Prime 1297 :=
  prime_of_lucas 1297 10 3 [(2, 4), (3, 4)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1423 : Nat.Prime 1423 :=
  prime_of_lucas 1423 3 3 [(2, 1), (3, 2), (79, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1459 : Nat.Prime 1459 :=
  prime_of_lucas 1459 3 3 [(2, 1), (3, 6)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1483 : Nat.Prime 1483 :=
  prime_of_lucas 1483 2 3 [(2, 1), (3, 1), (13, 1), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1567 : Nat.Prime 1567 :=
  prime_of_lucas 1567 3 3 [(2, 1), (3, 3), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1723 : Nat.Prime 1723 :=
  prime_of_lucas 1723 3 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1759 : Nat.Prime 1759 :=
  prime_of_lucas 1759 6 3 [(2, 1), (3, 1), (293, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_293)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1867 : Nat.Prime 1867 :=
  prime_of_lucas 1867 2 3 [(2, 1), (3, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_311)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1901 : Nat.Prime 1901 :=
  prime_of_lucas 1901 2 3 [(2, 2), (5, 2), (19, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 19))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1907 : Nat.Prime 1907 :=
  prime_of_lucas 1907 2 3 [(2, 1), (953, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_953)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1931 : Nat.Prime 1931 :=
  prime_of_lucas 1931 2 3 [(2, 1), (5, 1), (193, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 193))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1973 : Nat.Prime 1973 :=
  prime_of_lucas 1973 2 3 [(2, 2), (17, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1979 : Nat.Prime 1979 :=
  prime_of_lucas 1979 2 3 [(2, 1), (23, 1), (43, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 43))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1987 : Nat.Prime 1987 :=
  prime_of_lucas 1987 2 3 [(2, 1), (3, 1), (331, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_331)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1997 : Nat.Prime 1997 :=
  prime_of_lucas 1997 2 3 [(2, 2), (499, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_499)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2011 : Nat.Prime 2011 :=
  prime_of_lucas 2011 3 3 [(2, 1), (3, 1), (5, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2203 : Nat.Prime 2203 :=
  prime_of_lucas 2203 5 4 [(2, 1), (3, 1), (367, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_367)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2251 : Nat.Prime 2251 :=
  prime_of_lucas 2251 7 4 [(2, 1), (3, 2), (5, 3)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2267 : Nat.Prime 2267 :=
  prime_of_lucas 2267 2 4 [(2, 1), (11, 1), (103, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 103))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2393 : Nat.Prime 2393 :=
  prime_of_lucas 2393 3 4 [(2, 3), (13, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2579 : Nat.Prime 2579 :=
  prime_of_lucas 2579 2 4 [(2, 1), (1289, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1289)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2659 : Nat.Prime 2659 :=
  prime_of_lucas 2659 2 4 [(2, 1), (3, 1), (443, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_443)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2707 : Nat.Prime 2707 :=
  prime_of_lucas 2707 2 4 [(2, 1), (3, 1), (11, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2837 : Nat.Prime 2837 :=
  prime_of_lucas 2837 2 4 [(2, 2), (709, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_709)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2887 : Nat.Prime 2887 :=
  prime_of_lucas 2887 5 4 [(2, 1), (3, 1), (13, 1), (37, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 37))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3037 : Nat.Prime 3037 :=
  prime_of_lucas 3037 2 4 [(2, 2), (3, 1), (11, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3083 : Nat.Prime 3083 :=
  prime_of_lucas 3083 2 4 [(2, 1), (23, 1), (67, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 67))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3251 : Nat.Prime 3251 :=
  prime_of_lucas 3251 6 4 [(2, 1), (5, 3), (13, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 13))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3347 : Nat.Prime 3347 :=
  prime_of_lucas 3347 2 4 [(2, 1), (7, 1), (239, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_239)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3643 : Nat.Prime 3643 :=
  prime_of_lucas 3643 2 4 [(2, 1), (3, 1), (607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_607)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3691 : Nat.Prime 3691 :=
  prime_of_lucas 3691 2 4 [(2, 1), (3, 2), (5, 1), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3761 : Nat.Prime 3761 :=
  prime_of_lucas 3761 3 4 [(2, 4), (5, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3803 : Nat.Prime 3803 :=
  prime_of_lucas 3803 2 4 [(2, 1), (1901, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1901)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3947 : Nat.Prime 3947 :=
  prime_of_lucas 3947 2 4 [(2, 1), (1973, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_1973)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4003 : Nat.Prime 4003 :=
  prime_of_lucas 4003 2 4 [(2, 1), (3, 1), (23, 1), (29, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 23)
      · exact (by norm_num : Nat.Prime 29))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4019 : Nat.Prime 4019 :=
  prime_of_lucas 4019 2 4 [(2, 1), (7, 2), (41, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 41))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4091 : Nat.Prime 4091 :=
  prime_of_lucas 4091 2 4 [(2, 1), (5, 1), (409, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_409)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4549 : Nat.Prime 4549 :=
  prime_of_lucas 4549 6 4 [(2, 2), (3, 1), (379, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_379)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4889 : Nat.Prime 4889 :=
  prime_of_lucas 4889 3 4 [(2, 3), (13, 1), (47, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 47))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_5153 : Nat.Prime 5153 :=
  prime_of_lucas 5153 5 4 [(2, 5), (7, 1), (23, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 23))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_6079 : Nat.Prime 6079 :=
  prime_of_lucas 6079 17 4 [(2, 1), (3, 1), (1013, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1013)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_7607 : Nat.Prime 7607 :=
  prime_of_lucas 7607 5 4 [(2, 1), (3803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact prime_3803)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_8623 : Nat.Prime 8623 :=
  prime_of_lucas 8623 3 4 [(2, 1), (3, 2), (479, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_479)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_9283 : Nat.Prime 9283 :=
  prime_of_lucas 9283 2 4 [(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 17))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_10067 : Nat.Prime 10067 :=
  prime_of_lucas 10067 2 4 [(2, 1), (7, 1), (719, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_719)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_13219 : Nat.Prime 13219 :=
  prime_of_lucas 13219 3 4 [(2, 1), (3, 1), (2203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2203)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_15271 : Nat.Prime 15271 :=
  prime_of_lucas 15271 11 4 [(2, 1), (3, 1), (5, 1), (509, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_509)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_15671 : Nat.Prime 15671 :=
  prime_of_lucas 15671 13 4 [(2, 1), (5, 1), (1567, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_1567)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_18913 : Nat.Prime 18913 :=
  prime_of_lucas 18913 7 4 [(2, 5), (3, 1), (197, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 197))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_21859 : Nat.Prime 21859 :=
  prime_of_lucas 21859 2 4 [(2, 1), (3, 1), (3643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3643)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_22147 : Nat.Prime 22147 :=
  prime_of_lucas 22147 5 4 [(2, 1), (3, 1), (3691, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3691)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_24133 : Nat.Prime 24133 :=
  prime_of_lucas 24133 6 4 [(2, 2), (3, 1), (2011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2011)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_26437 : Nat.Prime 26437 :=
  prime_of_lucas 26437 5 4 [(2, 2), (3, 1), (2203, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2203)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_28579 : Nat.Prime 28579 :=
  prime_of_lucas 28579 2 4 [(2, 1), (3, 1), (11, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_433)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_30389 : Nat.Prime 30389 :=
  prime_of_lucas 30389 2 4 [(2, 2), (71, 1), (107, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 107))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_30949 : Nat.Prime 30949 :=
  prime_of_lucas 30949 10 4 [(2, 2), (3, 1), (2579, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2579)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_35141 : Nat.Prime 35141 :=
  prime_of_lucas 35141 2 5 [(2, 2), (5, 1), (7, 1), (251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_251)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_43717 : Nat.Prime 43717 :=
  prime_of_lucas 43717 5 5 [(2, 2), (3, 1), (3643, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3643)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_44809 : Nat.Prime 44809 :=
  prime_of_lucas 44809 11 5 [(2, 3), (3, 1), (1867, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_1867)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_86171 : Nat.Prime 86171 :=
  prime_of_lucas 86171 7 5 [(2, 1), (5, 1), (7, 1), (1231, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_1231)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_122921 : Nat.Prime 122921 :=
  prime_of_lucas 122921 3 5 [(2, 3), (5, 1), (7, 1), (439, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact prime_439)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_311533 : Nat.Prime 311533 :=
  prime_of_lucas 311533 23 5 [(2, 2), (3, 1), (13, 1), (1997, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1997)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_321313 : Nat.Prime 321313 :=
  prime_of_lucas 321313 7 5 [(2, 5), (3, 1), (3347, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3347)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_364669 : Nat.Prime 364669 :=
  prime_of_lucas 364669 2 5 [(2, 2), (3, 1), (30389, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_30389)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_365089 : Nat.Prime 365089 :=
  prime_of_lucas 365089 23 5 [(2, 5), (3, 1), (3803, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3803)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_503351 : Nat.Prime 503351 :=
  prime_of_lucas 503351 7 5 [(2, 1), (5, 2), (10067, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_10067)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_624469 : Nat.Prime 624469 :=
  prime_of_lucas 624469 11 6 [(2, 2), (3, 1), (13, 1), (4003, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_4003)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_773147 : Nat.Prime 773147 :=
  prime_of_lucas 773147 2 6 [(2, 1), (11, 1), (113, 1), (311, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 113)
      · exact prime_311)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_837373 : Nat.Prime 837373 :=
  prime_of_lucas 837373 5 6 [(2, 2), (3, 1), (31, 1), (2251, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_2251)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_903919 : Nat.Prime 903919 :=
  prime_of_lucas 903919 6 6 [(2, 1), (3, 1), (79, 1), (1907, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_1907)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1018763 : Nat.Prime 1018763 :=
  prime_of_lucas 1018763 2 6 [(2, 1), (23, 1), (22147, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 23)
      · exact prime_22147)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1681003 : Nat.Prime 1681003 :=
  prime_of_lucas 1681003 11 6 [(2, 1), (3, 2), (47, 1), (1987, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_1987)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1807837 : Nat.Prime 1807837 :=
  prime_of_lucas 1807837 7 6 [(2, 2), (3, 1), (79, 1), (1907, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 79)
      · exact prime_1907)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2023843 : Nat.Prime 2023843 :=
  prime_of_lucas 2023843 2 6 [(2, 1), (3, 1), (19, 1), (41, 1), (433, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_433)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2108461 : Nat.Prime 2108461 :=
  prime_of_lucas 2108461 2 6 [(2, 2), (3, 1), (5, 1), (35141, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_35141)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_7416361 : Nat.Prime 7416361 :=
  prime_of_lucas 7416361 11 6 [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 109))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_8550469 : Nat.Prime 8550469 :=
  prime_of_lucas 8550469 10 7 [(2, 2), (3, 3), (41, 1), (1931, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 41)
      · exact prime_1931)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_13035571 : Nat.Prime 13035571 :=
  prime_of_lucas 13035571 3 7 [(2, 1), (3, 1), (5, 1), (293, 1), (1483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_293
      · exact prime_1483)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_13152673 : Nat.Prime 13152673 :=
  prime_of_lucas 13152673 5 7 [(2, 5), (3, 3), (13, 1), (1171, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_1171)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_21084611 : Nat.Prime 21084611 :=
  prime_of_lucas 21084611 6 7 [(2, 1), (5, 1), (2108461, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_2108461)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_26071141 : Nat.Prime 26071141 :=
  prime_of_lucas 26071141 7 7 [(2, 2), (3, 1), (5, 1), (293, 1), (1483, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_293
      · exact prime_1483)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_32842549 : Nat.Prime 32842549 :=
  prime_of_lucas 32842549 6 7 [(2, 2), (3, 2), (223, 1), (4091, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_223
      · exact prime_4091)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_35564761 : Nat.Prime 35564761 :=
  prime_of_lucas 35564761 19 7 [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (1283, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 11)
      · exact prime_1283)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_47392381 : Nat.Prime 47392381 :=
  prime_of_lucas 47392381 6 7 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_1297)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_62629153 : Nat.Prime 62629153 :=
  prime_of_lucas 62629153 5 7 [(2, 5), (3, 1), (241, 1), (2707, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_241
      · exact prime_2707)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_120005989 : Nat.Prime 120005989 :=
  prime_of_lucas 120005989 6 7 [(2, 2), (3, 1), (2659, 1), (3761, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_2659
      · exact prime_3761)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_170368309 : Nat.Prime 170368309 :=
  prime_of_lucas 170368309 10 8 [(2, 2), (3, 2), (11, 1), (109, 1), (3947, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 109)
      · exact prime_3947)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1121268487 : Nat.Prime 1121268487 :=
  prime_of_lucas 1121268487 3 8 [(2, 1), (3, 1), (13, 1), (503, 1), (28579, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact prime_503
      · exact prime_28579)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_2932504769 : Nat.Prime 2932504769 :=
  prime_of_lucas 2932504769 3 9 [(2, 6), (31, 1), (521, 1), (2837, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 31)
      · exact prime_521
      · exact prime_2837)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_9152676139 : Nat.Prime 9152676139 :=
  prime_of_lucas 9152676139 2 9 [(2, 1), (3, 1), (17, 1), (29, 1), (509, 1), (6079, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 17)
      · exact (by norm_num : Nat.Prime 29)
      · exact prime_509
      · exact prime_6079)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_9785207941 : Nat.Prime 9785207941 :=
  prime_of_lucas 9785207941 7 9 [(2, 2), (3, 1), (5, 1), (8623, 1), (18913, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_8623
      · exact prime_18913)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_28136152951 : Nat.Prime 28136152951 :=
  prime_of_lucas 28136152951 3 9 [(2, 1), (3, 1), (5, 2), (89, 1), (409, 1), (5153, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 89)
      · exact prime_409
      · exact prime_5153)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_35273039401 : Nat.Prime 35273039401 :=
  prime_of_lucas 35273039401 7 10 [(2, 3), (3, 2), (5, 2), (47, 1), (293, 1), (1423, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_293
      · exact prime_1423)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_111349165273 : Nat.Prime 111349165273 :=
  prime_of_lucas 111349165273 5 10 [(2, 3), (3, 1), (47, 1), (61, 1), (331, 1), (4889, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 47)
      · exact (by norm_num : Nat.Prime 61)
      · exact prime_331
      · exact prime_4889)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_136992911173 : Nat.Prime 136992911173 :=
  prime_of_lucas 136992911173 6 10 [(2, 2), (3, 1), (13, 1), (67, 1), (1723, 1), (7607, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 13)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_1723
      · exact prime_7607)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_165768537521 : Nat.Prime 165768537521 :=
  prime_of_lucas 165768537521 3 10 [(2, 4), (5, 1), (47, 1), (2887, 1), (15271, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_2887
      · exact prime_15271)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_334305543667 : Nat.Prime 334305543667 :=
  prime_of_lucas 334305543667 2 10 [(2, 1), (3, 1), (19, 1), (2932504769, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_2932504769)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_366107045561 : Nat.Prime 366107045561 :=
  prime_of_lucas 366107045561 3 10 [(2, 3), (5, 1), (9152676139, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_9152676139)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_773339215189 : Nat.Prime 773339215189 :=
  prime_of_lucas 773339215189 6 11 [(2, 2), (3, 1), (443, 1), (9283, 1), (15671, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_443
      · exact prime_9283
      · exact prime_15671)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_1006649106109 : Nat.Prime 1006649106109 :=
  prime_of_lucas 1006649106109 6 11 [(2, 2), (3, 1), (67, 1), (4019, 1), (311533, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 67)
      · exact prime_4019
      · exact prime_311533)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_4680277611337 : Nat.Prime 4680277611337 :=
  prime_of_lucas 4680277611337 5 11 [(2, 3), (3, 2), (3083, 1), (21084611, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_3083
      · exact prime_21084611)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_6415042872829 : Nat.Prime 6415042872829 :=
  prime_of_lucas 6415042872829 2 11 [(2, 2), (3, 1), (19, 1), (28136152951, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 19)
      · exact prime_28136152951)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_479600229684911 : Nat.Prime 479600229684911 :=
  prime_of_lucas 479600229684911 11 13 [(2, 1), (5, 1), (131, 1), (366107045561, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 131)
      · exact prime_366107045561)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_6312498223112798581 : Nat.Prime 6312498223112798581 :=
  prime_of_lucas 6312498223112798581 6 16 [(2, 2), (3, 2), (5, 1), (73, 1), (233, 1), (1018763, 1), (2023843, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_233
      · exact prime_1018763
      · exact prime_2023843)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_7364581260298265011 : Nat.Prime 7364581260298265011 :=
  prime_of_lucas 7364581260298265011 2 16 [(2, 1), (3, 1), (5, 1), (7, 1), (73, 1), (233, 1), (1018763, 1), (2023843, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 73)
      · exact prime_233
      · exact prime_1018763
      · exact prime_2023843)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_88374975123579180133 : Nat.Prime 88374975123579180133 :=
  prime_of_lucas 88374975123579180133 2 17 [(2, 2), (3, 1), (7364581260298265011, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_7364581260298265011)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_252587078442657646537 : Nat.Prime 252587078442657646537 :=
  prime_of_lucas 252587078442657646537 7 18 [(2, 3), (3, 1), (829, 1), (1979, 1), (6415042872829, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact prime_829
      · exact prime_1979
      · exact prime_6415042872829)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_22447243681389111753781 : Nat.Prime 22447243681389111753781 :=
  prime_of_lucas 22447243681389111753781 10 19 [(2, 2), (3, 1), (5, 1), (229, 1), (311, 1), (1459, 1), (3037, 1), (3251, 1), (364669, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact prime_229
      · exact prime_311
      · exact prime_1459
      · exact prime_3037
      · exact prime_3251
      · exact prime_364669)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_434417855820434767471513 : Nat.Prime 434417855820434767471513 :=
  prime_of_lucas 434417855820434767471513 5 20 [(2, 3), (3, 1), (7, 1), (43, 1), (47, 1), (2267, 1), (503351, 1), (1121268487, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 7)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 47)
      · exact prime_2267
      · exact prime_503351
      · exact prime_1121268487)
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 :=
  prime_of_lucas 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 7 71 [(2, 2), (3, 3), (5, 1), (11, 1), (29, 1), (31, 1), (41, 1), (43, 1), (71, 1), (113, 1), (127, 1), (281, 1), (283, 1), (86171, 1), (122921, 1), (1681003, 1), (7416361, 1), (47392381, 1), (35273039401, 1), (111349165273, 1), (165768537521, 1)]
    (by decide) (by decide) (by decide +kernel)
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (by norm_num : Nat.Prime 2)
      · exact (by norm_num : Nat.Prime 3)
      · exact (by norm_num : Nat.Prime 5)
      · exact (by norm_num : Nat.Prime 11)
      · exact (by norm_num : Nat.Prime 29)
      · exact (by norm_num : Nat.Prime 31)
      · exact (by norm_num : Nat.Prime 41)
      · exact (by norm_num : Nat.Prime 43)
      · exact (by norm_num : Nat.Prime 71)
      · exact (by norm_num : Nat.Prime 113)
      · exact (by norm_num : Nat.Prime 127)
      · exact prime_281
      · exact prime_283
      · exact prime_86171
      · exact prime_122921
      · exact prime_1681003
      · exact prime_7416361
      · exact prime_47392381
      · exact prime_35273039401
      · exact prime_111349165273
      · exact prime_165768537521)
    (by decide +kernel) (by decide +kernel)

end MixedResidual

namespace MixedResidual


set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_131 : Excluded 131 :=
  composite (F := 269665073) (dvd_pow_add_one_of_powMod 2 (2*131) 269665073 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_139 : Excluded 139 :=
  composite (F := 557) (dvd_pow_add_one_of_powMod 2 (2*139) 557 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_163 : Excluded 163 :=
  composite (F := 653) (dvd_pow_add_one_of_powMod 2 (2*163) 653 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_179 : Excluded 179 :=
  composite (F := 31815461) (dvd_pow_add_one_of_powMod 2 (2*179) 31815461 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_211 : Excluded 211 :=
  composite (F := 95110361) (dvd_pow_add_one_of_powMod 2 (2*211) 95110361 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_227 : Excluded 227 :=
  composite (F := 83132849) (dvd_pow_add_one_of_powMod 2 (2*227) 83132849 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_251 : Excluded 251 :=
  composite (F := 5021) (dvd_pow_add_one_of_powMod 2 (2*251) 5021 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_283 : Excluded 283 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := successor h m2 prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*283) 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 3 (by decide) (by decide) (by decide +kernel)))
  have m37 := successor h m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by norm_num : Nat.Prime 37) (by decide) (ordinary_edge h only m3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (by decide) (by decide) (by decide : 37 ∣ 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061+1))
  have m19 := successor h m37 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h only m37 (by decide) (by decide) (by decide : 19 ∣ 37+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m19 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*283) 5 3 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m19 (by decide) (by decide) (by decide : 5 ∣ 19+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_307 : Excluded 307 :=
  composite (F := 1229) (dvd_pow_add_one_of_powMod 2 (2*307) 1229 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_331 : Excluded 331 :=
  composite (F := 589181) (dvd_pow_add_one_of_powMod 2 (2*331) 589181 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_347 : Excluded 347 :=
  composite (F := 2777) (dvd_pow_add_one_of_powMod 2 (2*347) 2777 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_379 : Excluded 379 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m4549 := successor h m2 prime_4549 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*379) 4549 3 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m4549 (by decide) (by decide) (by decide : 25 ∣ 4549+1)).trans (single_dvd h m4549)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_419 : Excluded 419 :=
  composite (F := 53633) (dvd_pow_add_one_of_powMod 2 (2*419) 53633 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_443 : Excluded 443 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m773339215189 := successor h m2 prime_773339215189 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*443) 773339215189 3 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m773339215189 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*443) 5 3 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m773339215189 (by decide) (by decide) (by decide : 5 ∣ 773339215189+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_467 : Excluded 467 :=
  composite (F := 13453337) (dvd_pow_add_one_of_powMod 2 (2*467) 13453337 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_491 : Excluded 491 :=
  composite (F := 3929) (dvd_pow_add_one_of_powMod 2 (2*491) 3929 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_499 : Excluded 499 :=
  composite (F := 1997) (dvd_pow_add_one_of_powMod 2 (2*499) 1997 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_523 : Excluded 523 :=
  composite (F := 8369) (dvd_pow_add_one_of_powMod 2 (2*523) 8369 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_547 : Excluded 547 :=
  composite (F := 67887077) (dvd_pow_add_one_of_powMod 2 (2*547) 67887077 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_563 : Excluded 563 :=
  composite (F := 51797) (dvd_pow_add_one_of_powMod 2 (2*563) 51797 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_571 : Excluded 571 :=
  composite (F := 94600997) (dvd_pow_add_one_of_powMod 2 (2*571) 94600997 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_587 : Excluded 587 :=
  composite (F := 2434616217281) (dvd_pow_add_one_of_powMod 2 (2*587) 2434616217281 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_619 : Excluded 619 :=
  composite (F := 2477) (dvd_pow_add_one_of_powMod 2 (2*619) 2477 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_643 : Excluded 643 :=
  composite (F := 5926025872693688636842717229) (dvd_pow_add_one_of_powMod 2 (2*643) 5926025872693688636842717229 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_659 : Excluded 659 :=
  composite (F := 5273) (dvd_pow_add_one_of_powMod 2 (2*659) 5273 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_683 : Excluded 683 :=
  composite (F := 4247404264818657138999305956174050798533446150193040233) (dvd_pow_add_one_of_powMod 2 (2*683) 4247404264818657138999305956174050798533446150193040233 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_691 : Excluded 691 :=
  composite (F := 11057) (dvd_pow_add_one_of_powMod 2 (2*691) 11057 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_739 : Excluded 739 :=
  composite (F := 2957) (dvd_pow_add_one_of_powMod 2 (2*739) 2957 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_787 : Excluded 787 :=
  composite (F := 14121929) (dvd_pow_add_one_of_powMod 2 (2*787) 14121929 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_811 : Excluded 811 :=
  composite (F := 5336381) (dvd_pow_add_one_of_powMod 2 (2*811) 5336381 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_827 : Excluded 827 :=
  composite (F := 36389) (dvd_pow_add_one_of_powMod 2 (2*827) 36389 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_859 : Excluded 859 :=
  composite (F := 18970157) (dvd_pow_add_one_of_powMod 2 (2*859) 18970157 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_883 : Excluded 883 :=
  composite (F := 3533) (dvd_pow_add_one_of_powMod 2 (2*883) 3533 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_907 : Excluded 907 :=
  composite (F := 267301538121080056247956934369) (dvd_pow_add_one_of_powMod 2 (2*907) 267301538121080056247956934369 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_947 : Excluded 947 :=
  composite (F := 189401) (dvd_pow_add_one_of_powMod 2 (2*947) 189401 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_971 : Excluded 971 :=
  composite (F := 19421) (dvd_pow_add_one_of_powMod 2 (2*971) 19421 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1019 : Excluded 1019 :=
  composite (F := 223030353552686687144432969) (dvd_pow_add_one_of_powMod 2 (2*1019) 223030353552686687144432969 3 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1051 : Excluded 1051 :=
  composite (F := 92489) (dvd_pow_add_one_of_powMod 2 (2*1051) 92489 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1091 : Excluded 1091 :=
  composite (F := 2070456161) (dvd_pow_add_one_of_powMod 2 (2*1091) 2070456161 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1123 : Excluded 1123 :=
  composite (F := 4493) (dvd_pow_add_one_of_powMod 2 (2*1123) 4493 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1163 : Excluded 1163 :=
  composite (F := 37217) (dvd_pow_add_one_of_powMod 2 (2*1163) 37217 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1171 : Excluded 1171 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m13152673 := successor h m2 prime_13152673 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1171) 13152673 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 19) (by decide) (by decide)
  exact (ordinary_edge h only m13152673 (by decide) (by decide) (by decide : 361 ∣ 13152673+1)).trans (single_dvd h m13152673)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1187 : Excluded 1187 :=
  composite (F := 9497) (dvd_pow_add_one_of_powMod 2 (2*1187) 9497 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1259 : Excluded 1259 :=
  composite (F := 28277141) (dvd_pow_add_one_of_powMod 2 (2*1259) 28277141 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1283 : Excluded 1283 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m5 := successor h m2 (by norm_num : Nat.Prime 5) (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1283) 5 4 (by decide) (by decide) (by decide +kernel)))
  have m35564761 := successor h m2 prime_35564761 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1283) 35564761 4 (by decide) (by decide) (by decide +kernel)))
  have m773147 := successor h m35564761 prime_773147 (by decide) (ordinary_edge h only m35564761 (by decide) (by decide) (by decide : 773147 ∣ 35564761+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact double_edge h m5 m773147 (by decide) (ordinary_edge h only m5 (by decide) (by decide) (by decide : 3 ∣ 5+1)) (ordinary_edge h only m773147 (by decide) (by decide) (by decide : 3 ∣ 773147+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1291 : Excluded 1291 :=
  composite (F := 5024694586458429351986046167371826130316951956646312584533) (dvd_pow_add_one_of_powMod 2 (2*1291) 5024694586458429351986046167371826130316951956646312584533 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1307 : Excluded 1307 :=
  composite (F := 684869) (dvd_pow_add_one_of_powMod 2 (2*1307) 684869 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1427 : Excluded 1427 :=
  composite (F := 713501) (dvd_pow_add_one_of_powMod 2 (2*1427) 713501 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1451 : Excluded 1451 :=
  composite (F := 133493) (dvd_pow_add_one_of_powMod 2 (2*1451) 133493 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1459 : Excluded 1459 :=
  composite (F := 30277164043193) (dvd_pow_add_one_of_powMod 2 (2*1459) 30277164043193 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1483 : Excluded 1483 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m26071141 := successor h m2 prime_26071141 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1483) 26071141 4 (by decide) (by decide) (by decide +kernel)))
  have m13035571 := successor h m26071141 prime_13035571 (by decide) (ordinary_edge h only m26071141 (by decide) (by decide) (by decide : 13035571 ∣ 26071141+1))
  apply no_square only (by norm_num : Nat.Prime 11) (by decide) (by decide)
  exact (ordinary_edge h only m13035571 (by decide) (by decide) (by decide : 121 ∣ 13035571+1)).trans (single_dvd h m13035571)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1499 : Excluded 1499 :=
  composite (F := 36123396542237915182866917) (dvd_pow_add_one_of_powMod 2 (2*1499) 36123396542237915182866917 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1523 : Excluded 1523 :=
  composite (F := 108020109149) (dvd_pow_add_one_of_powMod 2 (2*1523) 108020109149 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1531 : Excluded 1531 :=
  composite (F := 108970457) (dvd_pow_add_one_of_powMod 2 (2*1531) 108970457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1571 : Excluded 1571 :=
  composite (F := 691241) (dvd_pow_add_one_of_powMod 2 (2*1571) 691241 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1579 : Excluded 1579 :=
  composite (F := 6317) (dvd_pow_add_one_of_powMod 2 (2*1579) 6317 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1619 : Excluded 1619 :=
  composite (F := 12953) (dvd_pow_add_one_of_powMod 2 (2*1619) 12953 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1627 : Excluded 1627 :=
  composite (F := 45557) (dvd_pow_add_one_of_powMod 2 (2*1627) 45557 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1667 : Excluded 1667 :=
  composite (F := 38180969) (dvd_pow_add_one_of_powMod 2 (2*1667) 38180969 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1699 : Excluded 1699 :=
  composite (F := 67961) (dvd_pow_add_one_of_powMod 2 (2*1699) 67961 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1723 : Excluded 1723 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m136992911173 := successor h m2 prime_136992911173 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1723) 136992911173 4 (by decide) (by decide) (by decide +kernel)))
  have m9785207941 := successor h m136992911173 prime_9785207941 (by decide) (ordinary_edge h only m136992911173 (by decide) (by decide) (by decide : 9785207941 ∣ 136992911173+1))
  have m1759 := successor h m9785207941 prime_1759 (by decide) (ordinary_edge h only m9785207941 (by decide) (by decide) (by decide : 1759 ∣ 9785207941+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m1759 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1723) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m1759 (by decide) (by decide) (by decide : 5 ∣ 1759+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1747 : Excluded 1747 :=
  composite (F := 27953) (dvd_pow_add_one_of_powMod 2 (2*1747) 27953 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1787 : Excluded 1787 :=
  composite (F := 264375929) (dvd_pow_add_one_of_powMod 2 (2*1787) 264375929 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1811 : Excluded 1811 :=
  composite (F := 14489) (dvd_pow_add_one_of_powMod 2 (2*1811) 14489 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1867 : Excluded 1867 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m44809 := successor h m2 prime_44809 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1867) 44809 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m44809 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1867) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m44809 (by decide) (by decide) (by decide : 5 ∣ 44809+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1907 : Excluded 1907 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m1807837 := successor h m2 prime_1807837 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1907) 1807837 4 (by decide) (by decide) (by decide +kernel)))
  have m903919 := successor h m1807837 prime_903919 (by decide) (ordinary_edge h only m1807837 (by decide) (by decide) (by decide : 903919 ∣ 1807837+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m903919 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1907) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m903919 (by decide) (by decide) (by decide : 5 ∣ 903919+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1931 : Excluded 1931 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m8550469 := successor h m2 prime_8550469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1931) 8550469 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m8550469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1931) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m8550469 (by decide) (by decide) (by decide : 5 ∣ 8550469+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1979 : Excluded 1979 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m252587078442657646537 := successor h m2 prime_252587078442657646537 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1979) 252587078442657646537 4 (by decide) (by decide) (by decide +kernel)))
  have m29 := successor h m252587078442657646537 (by norm_num : Nat.Prime 29) (by decide) (ordinary_edge h only m252587078442657646537 (by decide) (by decide) (by decide : 29 ∣ 252587078442657646537+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m29 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*1979) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m29 (by decide) (by decide) (by decide : 5 ∣ 29+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_1987 : Excluded 1987 :=
  composite (F := 7949) (dvd_pow_add_one_of_powMod 2 (2*1987) 7949 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2003 : Excluded 2003 :=
  composite (F := 250739578049) (dvd_pow_add_one_of_powMod 2 (2*2003) 250739578049 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2011 : Excluded 2011 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m24133 := successor h m2 prime_24133 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2011) 24133 4 (by decide) (by decide) (by decide +kernel)))
  have m1097 := successor h m24133 prime_1097 (by decide) (ordinary_edge h only m24133 (by decide) (by decide) (by decide : 1097 ∣ 24133+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m1097 (by decide) (by decide) (by decide : 9 ∣ 1097+1)).trans (single_dvd h m1097)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2027 : Excluded 2027 :=
  composite (F := 16217) (dvd_pow_add_one_of_powMod 2 (2*2027) 16217 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2083 : Excluded 2083 :=
  composite (F := 5082521) (dvd_pow_add_one_of_powMod 2 (2*2083) 5082521 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2099 : Excluded 2099 :=
  composite (F := 92357) (dvd_pow_add_one_of_powMod 2 (2*2099) 92357 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2131 : Excluded 2131 :=
  composite (F := 33584561) (dvd_pow_add_one_of_powMod 2 (2*2131) 33584561 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2179 : Excluded 2179 :=
  composite (F := 409199473997) (dvd_pow_add_one_of_powMod 2 (2*2179) 409199473997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2203 : Excluded 2203 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m26437 := successor h m2 prime_26437 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2203) 26437 4 (by decide) (by decide) (by decide +kernel)))
  have m13219 := successor h m26437 prime_13219 (by decide) (ordinary_edge h only m26437 (by decide) (by decide) (by decide : 13219 ∣ 26437+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m13219 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2203) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m13219 (by decide) (by decide) (by decide : 5 ∣ 13219+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2243 : Excluded 2243 :=
  composite (F := 71777) (dvd_pow_add_one_of_powMod 2 (2*2243) 71777 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2251 : Excluded 2251 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m837373 := successor h m2 prime_837373 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2251) 837373 4 (by decide) (by decide) (by decide +kernel)))
  have m71 := successor h m837373 (by norm_num : Nat.Prime 71) (by decide) (ordinary_edge h only m837373 (by decide) (by decide) (by decide : 71 ∣ 837373+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m71 (by decide) (by decide) (by decide : 9 ∣ 71+1)).trans (single_dvd h m71)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2267 : Excluded 2267 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m434417855820434767471513 := successor h m2 prime_434417855820434767471513 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2267) 434417855820434767471513 4 (by decide) (by decide) (by decide +kernel)))
  have m2393 := successor h m434417855820434767471513 prime_2393 (by decide) (ordinary_edge h only m434417855820434767471513 (by decide) (by decide) (by decide : 2393 ∣ 434417855820434767471513+1))
  apply no_square only (by norm_num : Nat.Prime 3) (by decide) (by decide)
  exact (ordinary_edge h only m2393 (by decide) (by decide) (by decide : 9 ∣ 2393+1)).trans (single_dvd h m2393)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2339 : Excluded 2339 :=
  composite (F := 355529) (dvd_pow_add_one_of_powMod 2 (2*2339) 355529 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2347 : Excluded 2347 :=
  composite (F := 628997) (dvd_pow_add_one_of_powMod 2 (2*2347) 628997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2371 : Excluded 2371 :=
  composite (F := 493169) (dvd_pow_add_one_of_powMod 2 (2*2371) 493169 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2411 : Excluded 2411 :=
  composite (F := 18233804717) (dvd_pow_add_one_of_powMod 2 (2*2411) 18233804717 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2459 : Excluded 2459 :=
  composite (F := 4150793) (dvd_pow_add_one_of_powMod 2 (2*2459) 4150793 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2467 : Excluded 2467 :=
  composite (F := 1090384397) (dvd_pow_add_one_of_powMod 2 (2*2467) 1090384397 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2531 : Excluded 2531 :=
  composite (F := 20249) (dvd_pow_add_one_of_powMod 2 (2*2531) 20249 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2539 : Excluded 2539 :=
  composite (F := 101561) (dvd_pow_add_one_of_powMod 2 (2*2539) 101561 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2579 : Excluded 2579 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m30949 := successor h m2 prime_30949 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2579) 30949 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m30949 (by decide) (by decide) (by decide : 25 ∣ 30949+1)).trans (single_dvd h m30949)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_10000499 : Excluded 10000499 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m120005989 := successor h m2 prime_120005989 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*10000499) 120005989 7 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m120005989 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*10000499) 5 7 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m120005989 (by decide) (by decide) (by decide : 5 ∣ 120005989+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2683 : Excluded 2683 :=
  composite (F := 10733) (dvd_pow_add_one_of_powMod 2 (2*2683) 10733 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2699 : Excluded 2699 :=
  composite (F := 25669713977) (dvd_pow_add_one_of_powMod 2 (2*2699) 25669713977 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2707 : Excluded 2707 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m62629153 := successor h m2 prime_62629153 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*2707) 62629153 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 7) (by decide) (by decide)
  exact (ordinary_edge h only m62629153 (by decide) (by decide) (by decide : 49 ∣ 62629153+1)).trans (single_dvd h m62629153)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2731 : Excluded 2731 :=
  composite (F := 305873) (dvd_pow_add_one_of_powMod 2 (2*2731) 305873 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2803 : Excluded 2803 :=
  composite (F := 11213) (dvd_pow_add_one_of_powMod 2 (2*2803) 11213 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2819 : Excluded 2819 :=
  composite (F := 293177) (dvd_pow_add_one_of_powMod 2 (2*2819) 293177 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2843 : Excluded 2843 :=
  composite (F := 45021749) (dvd_pow_add_one_of_powMod 2 (2*2843) 45021749 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2851 : Excluded 2851 :=
  composite (F := 250889) (dvd_pow_add_one_of_powMod 2 (2*2851) 250889 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2939 : Excluded 2939 :=
  composite (F := 199853) (dvd_pow_add_one_of_powMod 2 (2*2939) 199853 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2963 : Excluded 2963 :=
  composite (F := 896781581) (dvd_pow_add_one_of_powMod 2 (2*2963) 896781581 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_2971 : Excluded 2971 :=
  composite (F := 125579422939736807686037) (dvd_pow_add_one_of_powMod 2 (2*2971) 125579422939736807686037 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3011 : Excluded 3011 :=
  composite (F := 7220236266209) (dvd_pow_add_one_of_powMod 2 (2*3011) 7220236266209 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3019 : Excluded 3019 :=
  composite (F := 3034173155873) (dvd_pow_add_one_of_powMod 2 (2*3019) 3034173155873 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3067 : Excluded 3067 :=
  composite (F := 12269) (dvd_pow_add_one_of_powMod 2 (2*3067) 12269 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3083 : Excluded 3083 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m4680277611337 := successor h m2 prime_4680277611337 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3083) 4680277611337 4 (by decide) (by decide) (by decide +kernel)))
  have m334305543667 := successor h m4680277611337 prime_334305543667 (by decide) (ordinary_edge h only m4680277611337 (by decide) (by decide) (by decide : 334305543667 ∣ 4680277611337+1))
  have m37 := successor h m334305543667 (by norm_num : Nat.Prime 37) (by decide) (ordinary_edge h only m334305543667 (by decide) (by decide) (by decide : 37 ∣ 334305543667+1))
  have m19 := successor h m37 (by norm_num : Nat.Prime 19) (by decide) (ordinary_edge h only m37 (by decide) (by decide) (by decide : 19 ∣ 37+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m19 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3083) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m19 (by decide) (by decide) (by decide : 5 ∣ 19+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3163 : Excluded 3163 :=
  composite (F := 12653) (dvd_pow_add_one_of_powMod 2 (2*3163) 12653 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3187 : Excluded 3187 :=
  composite (F := 50993) (dvd_pow_add_one_of_powMod 2 (2*3187) 50993 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3203 : Excluded 3203 :=
  composite (F := 9557753) (dvd_pow_add_one_of_powMod 2 (2*3203) 9557753 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3251 : Excluded 3251 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m22447243681389111753781 := successor h m2 prime_22447243681389111753781 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3251) 22447243681389111753781 4 (by decide) (by decide) (by decide +kernel)))
  have m88374975123579180133 := successor h m22447243681389111753781 prime_88374975123579180133 (by decide) (ordinary_edge h only m22447243681389111753781 (by decide) (by decide) (by decide : 88374975123579180133 ∣ 22447243681389111753781+1))
  have m6312498223112798581 := successor h m88374975123579180133 prime_6312498223112798581 (by decide) (ordinary_edge h only m88374975123579180133 (by decide) (by decide) (by decide : 6312498223112798581 ∣ 88374975123579180133+1))
  have m479600229684911 := successor h m6312498223112798581 prime_479600229684911 (by decide) (ordinary_edge h only m6312498223112798581 (by decide) (by decide) (by decide : 479600229684911 ∣ 6312498223112798581+1))
  apply no_square only (by norm_num : Nat.Prime 7) (by decide) (by decide)
  exact (ordinary_edge h only m479600229684911 (by decide) (by decide) (by decide : 49 ∣ 479600229684911+1)).trans (single_dvd h m479600229684911)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3259 : Excluded 3259 :=
  composite (F := 13037) (dvd_pow_add_one_of_powMod 2 (2*3259) 13037 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3299 : Excluded 3299 :=
  composite (F := 26393) (dvd_pow_add_one_of_powMod 2 (2*3299) 26393 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3307 : Excluded 3307 :=
  composite (F := 13229) (dvd_pow_add_one_of_powMod 2 (2*3307) 13229 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3323 : Excluded 3323 :=
  composite (F := 454651783349) (dvd_pow_add_one_of_powMod 2 (2*3323) 454651783349 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3331 : Excluded 3331 :=
  composite (F := 1252457) (dvd_pow_add_one_of_powMod 2 (2*3331) 1252457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3347 : Excluded 3347 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m321313 := successor h m2 prime_321313 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3347) 321313 4 (by decide) (by decide) (by decide +kernel)))
  have m59 := successor h m321313 (by norm_num : Nat.Prime 59) (by decide) (ordinary_edge h only m321313 (by decide) (by decide) (by decide : 59 ∣ 321313+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m59 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3347) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m59 (by decide) (by decide) (by decide : 5 ∣ 59+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3371 : Excluded 3371 :=
  composite (F := 2534993) (dvd_pow_add_one_of_powMod 2 (2*3371) 2534993 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3467 : Excluded 3467 :=
  composite (F := 27737) (dvd_pow_add_one_of_powMod 2 (2*3467) 27737 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3491 : Excluded 3491 :=
  composite (F := 69821) (dvd_pow_add_one_of_powMod 2 (2*3491) 69821 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3499 : Excluded 3499 :=
  composite (F := 13997) (dvd_pow_add_one_of_powMod 2 (2*3499) 13997 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3539 : Excluded 3539 :=
  composite (F := 2491457) (dvd_pow_add_one_of_powMod 2 (2*3539) 2491457 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3547 : Excluded 3547 :=
  composite (F := 18955169) (dvd_pow_add_one_of_powMod 2 (2*3547) 18955169 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3571 : Excluded 3571 :=
  composite (F := 553747829) (dvd_pow_add_one_of_powMod 2 (2*3571) 553747829 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3643 : Excluded 3643 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m43717 := successor h m2 prime_43717 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3643) 43717 4 (by decide) (by decide) (by decide +kernel)))
  have m21859 := successor h m43717 prime_21859 (by decide) (ordinary_edge h only m43717 (by decide) (by decide) (by decide : 21859 ∣ 43717+1))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m21859 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3643) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m21859 (by decide) (by decide) (by decide : 5 ∣ 21859+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3659 : Excluded 3659 :=
  composite (F := 468353) (dvd_pow_add_one_of_powMod 2 (2*3659) 468353 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3691 : Excluded 3691 :=
  composite (F := 103349) (dvd_pow_add_one_of_powMod 2 (2*3691) 103349 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3739 : Excluded 3739 :=
  composite (F := 14957) (dvd_pow_add_one_of_powMod 2 (2*3739) 14957 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3779 : Excluded 3779 :=
  composite (F := 166502741) (dvd_pow_add_one_of_powMod 2 (2*3779) 166502741 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3803 : Excluded 3803 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m365089 := successor h m2 prime_365089 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3803) 365089 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m365089 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3803) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m365089 (by decide) (by decide) (by decide : 5 ∣ 365089+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3851 : Excluded 3851 :=
  composite (F := 30809) (dvd_pow_add_one_of_powMod 2 (2*3851) 30809 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3907 : Excluded 3907 :=
  composite (F := 15629) (dvd_pow_add_one_of_powMod 2 (2*3907) 15629 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3923 : Excluded 3923 :=
  composite (F := 4315301) (dvd_pow_add_one_of_powMod 2 (2*3923) 4315301 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3931 : Excluded 3931 :=
  composite (F := 298757) (dvd_pow_add_one_of_powMod 2 (2*3931) 298757 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_3947 : Excluded 3947 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m170368309 := successor h m2 prime_170368309 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3947) 170368309 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m170368309 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*3947) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m170368309 (by decide) (by decide) (by decide : 5 ∣ 170368309+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_4003 : Excluded 4003 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m624469 := successor h m2 prime_624469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4003) 624469 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m624469 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4003) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m624469 (by decide) (by decide) (by decide : 5 ∣ 624469+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_4019 : Excluded 4019 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m1006649106109 := successor h m2 prime_1006649106109 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4019) 1006649106109 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact double_edge h m2 m1006649106109 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4019) 5 4 (by decide) (by decide) (by decide +kernel))) (ordinary_edge h only m1006649106109 (by decide) (by decide) (by decide : 5 ∣ 1006649106109+1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_4027 : Excluded 4027 :=
  composite (F := 64433) (dvd_pow_add_one_of_powMod 2 (2*4027) 64433 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_4051 : Excluded 4051 :=
  composite (F := 11634473) (dvd_pow_add_one_of_powMod 2 (2*4051) 11634473 4 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem forbid_4091 : Excluded 4091 := by
  intro n m h only hb om hd
  have m2 := two_mem h hb om
  have m32842549 := successor h m2 prime_32842549 (by decide) (index_edge hb om hd (dvd_pow_add_one_of_powMod 2 (2*4091) 32842549 4 (by decide) (by decide) (by decide +kernel)))
  apply no_square only (by norm_num : Nat.Prime 5) (by decide) (by decide)
  exact (ordinary_edge h only m32842549 (by decide) (by decide) (by decide : 25 ∣ 32842549+1)).trans (single_dvd h m32842549)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem square_2659 : Excluded (2659^2) :=
  composite (F := 1640305193) (dvd_pow_add_one_of_powMod 2 (2*7070281) 1640305193 7 (by decide) (by decide) (by decide +kernel)) (by decide) (by decide +kernel)

end MixedResidual


namespace MixedResidual


set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_0 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_131 h only hb om single
  · exact forbid_139 h only hb om single
  · exact forbid_163 h only hb om single
  · exact forbid_179 h only hb om single
  · exact forbid_211 h only hb om single
  · exact forbid_227 h only hb om single
  · exact forbid_251 h only hb om single
  · exact forbid_283 h only hb om single
  · exact forbid_307 h only hb om single
  · exact forbid_331 h only hb om single
  · exact forbid_347 h only hb om single
  · exact forbid_379 h only hb om single
  · exact forbid_419 h only hb om single
  · exact forbid_443 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_1 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_467 h only hb om single
  · exact forbid_491 h only hb om single
  · exact forbid_499 h only hb om single
  · exact forbid_523 h only hb om single
  · exact forbid_547 h only hb om single
  · exact forbid_563 h only hb om single
  · exact forbid_571 h only hb om single
  · exact forbid_587 h only hb om single
  · exact forbid_619 h only hb om single
  · exact forbid_643 h only hb om single
  · exact forbid_659 h only hb om single
  · exact forbid_683 h only hb om single
  · exact forbid_691 h only hb om single
  · exact forbid_739 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_2 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_787 h only hb om single
  · exact forbid_811 h only hb om single
  · exact forbid_827 h only hb om single
  · exact forbid_859 h only hb om single
  · exact forbid_883 h only hb om single
  · exact forbid_907 h only hb om single
  · exact forbid_947 h only hb om single
  · exact forbid_971 h only hb om single
  · exact forbid_1019 h only hb om single
  · exact forbid_1051 h only hb om single
  · exact forbid_1091 h only hb om single
  · exact forbid_1123 h only hb om single
  · exact forbid_1163 h only hb om single
  · exact forbid_1171 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_3 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_1187 h only hb om single
  · exact forbid_1259 h only hb om single
  · exact forbid_1283 h only hb om single
  · exact forbid_1291 h only hb om single
  · exact forbid_1307 h only hb om single
  · exact forbid_1427 h only hb om single
  · exact forbid_1451 h only hb om single
  · exact forbid_1459 h only hb om single
  · exact forbid_1483 h only hb om single
  · exact forbid_1499 h only hb om single
  · exact forbid_1523 h only hb om single
  · exact forbid_1531 h only hb om single
  · exact forbid_1571 h only hb om single
  · exact forbid_1579 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_4 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_1619 h only hb om single
  · exact forbid_1627 h only hb om single
  · exact forbid_1667 h only hb om single
  · exact forbid_1699 h only hb om single
  · exact forbid_1723 h only hb om single
  · exact forbid_1747 h only hb om single
  · exact forbid_1787 h only hb om single
  · exact forbid_1811 h only hb om single
  · exact forbid_1867 h only hb om single
  · exact forbid_1907 h only hb om single
  · exact forbid_1931 h only hb om single
  · exact forbid_1979 h only hb om single
  · exact forbid_1987 h only hb om single
  · exact forbid_2003 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_5 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2011 h only hb om single
  · exact forbid_2027 h only hb om single
  · exact forbid_2083 h only hb om single
  · exact forbid_2099 h only hb om single
  · exact forbid_2131 h only hb om single
  · exact forbid_2179 h only hb om single
  · exact forbid_2203 h only hb om single
  · exact forbid_2243 h only hb om single
  · exact forbid_2251 h only hb om single
  · exact forbid_2267 h only hb om single
  · exact forbid_2339 h only hb om single
  · exact forbid_2347 h only hb om single
  · exact forbid_2371 h only hb om single
  · exact forbid_2411 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_6 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2459, 2467, 2531, 2539, 2579, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2459 h only hb om single
  · exact forbid_2467 h only hb om single
  · exact forbid_2531 h only hb om single
  · exact forbid_2539 h only hb om single
  · exact forbid_2579 h only hb om single
  · exact forbid_2683 h only hb om single
  · exact forbid_2699 h only hb om single
  · exact forbid_2707 h only hb om single
  · exact forbid_2731 h only hb om single
  · exact forbid_2803 h only hb om single
  · exact forbid_2819 h only hb om single
  · exact forbid_2843 h only hb om single
  · exact forbid_2851 h only hb om single
  · exact forbid_2939 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_7 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2963 h only hb om single
  · exact forbid_2971 h only hb om single
  · exact forbid_3011 h only hb om single
  · exact forbid_3019 h only hb om single
  · exact forbid_3067 h only hb om single
  · exact forbid_3083 h only hb om single
  · exact forbid_3163 h only hb om single
  · exact forbid_3187 h only hb om single
  · exact forbid_3203 h only hb om single
  · exact forbid_3251 h only hb om single
  · exact forbid_3259 h only hb om single
  · exact forbid_3299 h only hb om single
  · exact forbid_3307 h only hb om single
  · exact forbid_3323 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_8 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_3331 h only hb om single
  · exact forbid_3347 h only hb om single
  · exact forbid_3371 h only hb om single
  · exact forbid_3467 h only hb om single
  · exact forbid_3491 h only hb om single
  · exact forbid_3499 h only hb om single
  · exact forbid_3539 h only hb om single
  · exact forbid_3547 h only hb om single
  · exact forbid_3571 h only hb om single
  · exact forbid_3643 h only hb om single
  · exact forbid_3659 h only hb om single
  · exact forbid_3691 h only hb om single
  · exact forbid_3739 h only hb om single
  · exact forbid_3779 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem block_1_9 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_3803 h only hb om single
  · exact forbid_3851 h only hb om single
  · exact forbid_3907 h only hb om single
  · exact forbid_3923 h only hb om single
  · exact forbid_3931 h only hb om single
  · exact forbid_3947 h only hb om single
  · exact forbid_4003 h only hb om single
  · exact forbid_4019 h only hb om single
  · exact forbid_4027 h only hb om single
  · exact forbid_4051 h only hb om single
  · exact forbid_4091 h only hb om single
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def blocks_1 : List (List ℕ) := [[131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443], [467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739], [787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171], [1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579], [1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003], [2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411], [2459, 2467, 2531, 2539, 2579, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939], [2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323], [3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779], [3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def properDivisors : Array ℕ := #[0, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 13, 0, 3, 17, 0, 3, 0, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 13, 0, 3, 5, 0, 3, 0, 23, 3, 0, 0, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 19, 0, 3, 11, 0, 3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 29, 0, 3, 13, 7, 3, 0, 5, 3, 0, 11, 3, 5, 17, 3, 0, 13, 3, 7, 0, 3, 11, 5, 3, 0, 7, 3, 5, 0, 3, 17, 31, 3, 0, 0, 3, 0, 5, 3, 7, 23, 3, 5, 11, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 11, 13, 3, 5, 29, 3, 7, 19, 3, 23, 17, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 31, 13, 3, 0, 5, 3, 19, 0, 3, 5, 0, 3, 37, 0, 3, 41, 7, 3, 0, 5, 3, 0, 17, 3, 5, 19, 3, 11, 0, 3, 7, 31, 3, 0, 5, 3, 0, 7, 3, 5, 13, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 7, 29, 3, 5, 0, 3, 0, 7, 3, 11, 0, 3, 19, 5, 3, 13, 0, 3, 5, 0, 3, 7, 17, 3, 0, 0, 3, 0, 5, 3, 29, 11, 3, 5, 23, 3, 0, 0, 3, 17, 0, 3, 7, 5, 3, 0, 41, 3, 5, 7, 3, 0, 0, 3, 13, 47, 3, 23, 5, 3, 0, 0, 3, 5, 11, 3, 0, 13, 3, 19, 7, 3, 37, 5, 3, 11, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 41, 5, 3, 17, 7, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 47, 5, 3, 7, 13, 3, 5, 37, 3, 0, 7, 3, 0, 0, 3, 29, 5, 3, 0, 0, 3, 5, 17, 3, 7, 0, 3, 0, 11, 3, 13, 5, 3, 31, 43, 3, 5, 0, 3, 11, 0, 3, 0, 13, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 31, 3, 5, 41, 3, 13, 23, 3, 11, 7, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 0, 3, 7, 0, 3, 17, 5, 3, 23, 7, 3, 5, 0, 3, 0, 19, 3, 29, 0, 3, 11, 5, 3, 7, 0, 3, 5, 53, 3, 0, 7, 3, 0, 37, 3, 43, 5, 3, 0, 17, 3, 5, 11, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 11, 23, 3, 5, 0, 3, 0, 0, 3, 13, 0, 3, 7, 5, 3, 0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def checkedIndex (j : ℕ) : Bool :=
  let r := 8*j+3
  let f := properDivisors[j]?.getD 0
  decide (r ≤ 127 ∨ (2 ≤ f ∧ f < r ∧ r % f = 0) ∨ r ∈ ([2659] : List ℕ) ∨ (blocks_1).any (fun b => r ∈ b) = true)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def checkedBlock (b : ℕ) : Bool :=
  (List.range 16).all (fun i => checkedIndex (16*b+i))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_0 : checkedBlock 0 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_1 : checkedBlock 1 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_2 : checkedBlock 2 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_3 : checkedBlock 3 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_4 : checkedBlock 4 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_5 : checkedBlock 5 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_6 : checkedBlock 6 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_7 : checkedBlock 7 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_8 : checkedBlock 8 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_9 : checkedBlock 9 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_10 : checkedBlock 10 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_11 : checkedBlock 11 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_12 : checkedBlock 12 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_13 : checkedBlock 13 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_14 : checkedBlock 14 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_15 : checkedBlock 15 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_16 : checkedBlock 16 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_17 : checkedBlock 17 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_18 : checkedBlock 18 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_19 : checkedBlock 19 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_20 : checkedBlock 20 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_21 : checkedBlock 21 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_22 : checkedBlock 22 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_23 : checkedBlock 23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_24 : checkedBlock 24 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_25 : checkedBlock 25 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_26 : checkedBlock 26 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_27 : checkedBlock 27 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_28 : checkedBlock 28 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_29 : checkedBlock 29 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_30 : checkedBlock 30 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem blockCheck_31 : checkedBlock 31 = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem checked_at {j : ℕ} (hj : j < 512) : checkedIndex j = true := by
  let b := j/16
  let i := j%16
  have hb : b < 32 := by dsimp [b]; omega
  have hi : i < 16 := Nat.mod_lt _ (by decide)
  have member : b ∈ (List.range 32) := List.mem_range.mpr hb
  change b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ) at member
  have allBlocks : ∀ a ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ), checkedBlock a = true := by
    simp only [List.forall_mem_cons]
    exact ⟨blockCheck_0, blockCheck_1, blockCheck_2, blockCheck_3, blockCheck_4, blockCheck_5, blockCheck_6, blockCheck_7, blockCheck_8, blockCheck_9, blockCheck_10, blockCheck_11, blockCheck_12, blockCheck_13, blockCheck_14, blockCheck_15, blockCheck_16, blockCheck_17, blockCheck_18, blockCheck_19, blockCheck_20, blockCheck_21, blockCheck_22, blockCheck_23, blockCheck_24, blockCheck_25, blockCheck_26, blockCheck_27, blockCheck_28, blockCheck_29, blockCheck_30, blockCheck_31, fun _ h => (List.not_mem_nil h).elim⟩
  have check := List.all_eq_true.mp (allBlocks b member) i (List.mem_range.mpr hi)
  have eqn : 16*b+i = j := by dsimp [b, i]; omega
  simpa only [eqn] using check

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem possible_1 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([2659] : List ℕ) := by
  let j := r / 8
  have hj : j < 512 := by dsimp [j]; omega
  have heq : 8*j+3 = r := by dsimp [j]; omega
  let f := properDivisors[j]?.getD 0
  have hc := checked_at hj
  change decide (8*j+3 ≤ 127 ∨ (2 ≤ f ∧ f < 8*j+3 ∧ (8*j+3) % f = 0) ∨ 8*j+3 ∈ ([2659] : List ℕ) ∨ (blocks_1).any (fun b => 8*j+3 ∈ b) = true) = true at hc
  rw [heq] at hc
  rcases of_decide_eq_true hc with a | a | ok | incl
  · omega
  · obtain ⟨lower, upper, divisible⟩ := a
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero divisible) with eq | eq <;> omega
  · exact ok
  obtain ⟨b,member,has⟩ := List.any_eq_true.mp incl
  have rb := of_decide_eq_true has
  simp only [blocks_1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (block_1_0 h only hb om eqn hr rb).elim
  · exact (block_1_1 h only hb om eqn hr rb).elim
  · exact (block_1_2 h only hb om eqn hr rb).elim
  · exact (block_1_3 h only hb om eqn hr rb).elim
  · exact (block_1_4 h only hb om eqn hr rb).elim
  · exact (block_1_5 h only hb om eqn hr rb).elim
  · exact (block_1_6 h only hb om eqn hr rb).elim
  · exact (block_1_7 h only hb om eqn hr rb).elim
  · exact (block_1_8 h only hb om eqn hr rb).elim
  · exact (block_1_9 h only hb om eqn hr rb).elim


set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem possible_single {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : r.Prime) (hr : r ∣ m)
    (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) : r ∈ ([2659] : List ℕ) :=
  possible_1 h only hb om (one_mul m).symm hp hr lo hi res

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem possible_2657 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 2657*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([2659] : List ℕ) :=
  possible_single h only hb om hp (hr.trans (eqn ▸ dvd_mul_left k 2657)) lo hi res

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem possible_3761 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 3761*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([] : List ℕ) := by
  have onlyCandidate := possible_single h only hb om hp (hr.trans (eqn ▸ dvd_mul_left k 3761)) lo hi res
  have er : r = 2659 := List.mem_singleton.mp onlyCandidate
  subst r
  exact (forbid_10000499 h only hb om (eqn ▸ Nat.mul_dvd_mul_left 3761 hr)).elim

end MixedResidual
namespace ResidualWindowGap

/-- Every prime factor is exceptional for the indicated branch or at least 4099. -/
def PrimeWindow (p k : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ k → (p = 2657 ∧ r = 2659) ∨ 4099 ≤ r

/-- Use the old prime profile and the finite obstructions only at their stated ranges. -/
theorem combine {p k : ℕ}
    (prior : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r ∧ (r % 8 = 3 ∨ 4096 < r))
    (window : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r → r ≤ 4096 → r % 8 = 3 →
      p = 2657 ∧ r = 2659) : PrimeWindow p k := by
  intro r hr hd
  obtain ⟨lo, rem⟩ := prior r hr hd
  by_cases hi : r ≤ 4096
  · exact Or.inl (window r hr hd lo hi (rem.resolve_right (Nat.not_lt.mpr hi)))
  · right
    have composite97 : r ≠ 4097 := by
      rintro rfl
      have bad := hr.eq_one_or_self_of_dvd 17 ⟨241,rfl⟩
      omega
    have composite98 : r ≠ 4098 := by
      rintro rfl
      have bad := hr.eq_one_or_self_of_dvd 2 ⟨2049,rfl⟩
      omega
    omega

/-- If the least factor is 2659 then all cases of its complementary cofactor,
including a repeated factor of 2659, are retained. -/
theorem least_factor_cases {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k) :
    k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k) ∨
      (p = 2657 ∧ k.minFac = 2659 ∧ (k = 2659 ∨ 2659^2 ∣ k ∨
        ∃ t : ℕ, k = 2659*t ∧ 4099 ≤ t.minFac ∧ 4099 ≤ t)) := by
  by_cases one : k = 1
  · exact Or.inl one
  have kd := Nat.minFac_dvd k
  have kl := Nat.le_of_dvd pos kd
  rcases win k.minFac (Nat.minFac_prime one) kd with ⟨ep, ef⟩ | large
  · rw [ef] at kd
    obtain ⟨t, eq⟩ := kd
    refine Or.inr (Or.inr ⟨ep, ef, ?_⟩)
    by_cases unit : t = 1
    · exact Or.inl (by simpa [unit] using eq)
    have pt : 0 < t := by omega
    have td : t ∣ k := eq ▸ dvd_mul_left t 2659
    have fd := Nat.minFac_dvd t
    rcases win t.minFac (Nat.minFac_prime unit) (fd.trans td) with ⟨_, e⟩ | large
    · rw [e] at fd
      refine Or.inr (Or.inl ?_)
      change 2659 * 2659 ∣ k
      rw [eq]
      exact Nat.mul_dvd_mul_left 2659 fd
    · exact Or.inr (Or.inr ⟨t, eq, large, large.trans (Nat.le_of_dvd pt fd)⟩)
  · exact Or.inr (Or.inl ⟨large, large.trans kl⟩)

/-- The two possible small cofactors are exact. -/
theorem cofactor_gap {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k) :
    k = 1 ∨ (p = 2657 ∧ k = 2659) ∨ 4099 ≤ k := by
  rcases least_factor_cases pos win with h | ⟨_,h⟩ | ⟨ep,_,h | hs | ⟨t,eq,_,ht⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨ep,h⟩)
  · have bound := Nat.le_of_dvd pos hs
    exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- Eliminating the lone exceptional divisor gives the common least-factor gap. -/
theorem no_exception {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k)
    (no : ¬ (p = 2657 ∧ 2659 ∣ k)) : k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k) := by
  rcases least_factor_cases pos win with unit | large | ⟨ep, ef, _⟩
  · exact Or.inl unit
  · exact Or.inr large
  · exact (no ⟨ep, ef ▸ Nat.minFac_dvd k⟩).elim

/-- The square obstruction converts a surviving exceptional divisor into an
exact single factor. Its complement is either one or has a large least prime. -/
theorem exceptional_gap {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k)
    (exceptional : 2659 ∣ k) (square : ¬2659^2 ∣ k) :
    p = 2657 ∧ (k = 2659 ∨ ∃ t : ℕ,
      k = 2659*t ∧ 4099 ≤ t.minFac ∧ 4099 ≤ t ∧ 10899241 ≤ k) := by
  have low := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2659) exceptional
  rcases least_factor_cases pos win with u | ⟨big,_⟩ | ⟨ep,_,one | sq | ⟨t,eq,hm,ht⟩⟩
  · have le := Nat.le_of_dvd pos exceptional
    omega
  · omega
  · exact ⟨ep, Or.inl one⟩
  · exact (square sq).elim
  · exact ⟨ep, Or.inr ⟨t, eq, hm, ht, by omega⟩⟩

/-- Binary valuations in the two distinguished branches. -/
theorem valuation_2657 {a k : ℕ} (b : a = 2*(2657*k)) (pos : 0 < k)
    (w : PrimeWindow 2657 k) : a = 5314 ∨ a = 14129926 ∨ 21782086 ≤ a := by
  rcases cofactor_gap pos w with u | ⟨_,e⟩ | high <;> omega

theorem valuation_3761 {a k : ℕ} (b : a = 2*(3761*k)) (pos : 0 < k)
    (w : PrimeWindow 3761 k) : a = 7522 ∨ 30832678 ≤ a := by
  rcases cofactor_gap pos w with u | ⟨e,_⟩ | high <;> omega

/-- Classify all small prime divisors of the odd exponent, before choosing
either residual prime branch. Each premise has only its original range. -/
theorem prime_support {r : ℕ} (small : r ≤ 127 → r = 3)
    (res : r % 8 = 1 ∨ r % 8 = 3)
    (ones : r % 8 = 1 → r = 2657 ∨ r = 3761)
    (threes : 127 < r → r % 8 = 3 → r = 2659) :
    r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761 := by
  by_cases lo : r ≤ 127
  · exact Or.inl (small lo)
  rcases res with one | three
  · rcases ones one with a | b
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inr b))
  · exact Or.inr (Or.inr (Or.inl (threes (by omega) three)))

end ResidualWindowGap


namespace ResidualWindowApplication

open MixedResidual ResidualWindowGap

/-- In the entire odd multiplier, these four primes are the only possible prime
divisors at most 4096. This contains no assertion that all four occur. -/
theorem prime_divisors_through_4096 {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : r.Prime) (hd : r ∣ m) (hi : r ≤ 4096) :
    r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761 := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  exact prime_support (BinarySmallResidues.small_prime_eq_three h only hb om hp hd)
    (BinaryDivisorResidues.prime_residue h only hb om hp hd)
    (BinaryLeastPrime53.finite_alternatives_unconditional h only binary om hp hd hi)
    (fun lo res => List.mem_singleton.mp (possible_single h only hb om hp hd lo hi res))

/-- Once the 2659 divisor is ruled out, the small-prime list contracts to
three values without rerunning either finite certificate. -/
theorem prime_divisors_without_2659 {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (binary : padicValNat 2 n = 2*m) (om : Odd m)
    (hp : r.Prime) (hd : r ∣ m) (hi : r ≤ 4096) (no : ¬ 2659 ∣ m) :
    r = 3 ∨ r = 2657 ∨ r = 3761 := by
  rcases prime_divisors_through_4096 h only binary om hp hd hi with a | b | c | d
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact (no (c ▸ hd)).elim
  · exact Or.inr (Or.inr d)

variable {n m p k : ℕ}

/-- Branch-specific prime profile after the finite exclusions. -/
theorem cofactor_prime_window (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p = 2657 ∨ p = 3761)
    (hm : m = p*k) : PrimeWindow p k := by
  have hb := (Nat.factorization_def n Nat.prime_two).trans binary
  have old := BinaryResidualCofactorProfile.cofactor_profile h only binary om hp hm
  apply combine old.2.1
  intro r prime dvd lo hi res
  rcases hp with rfl | rfl
  · exact ⟨rfl, List.mem_singleton.mp (possible_2657 h only hb om hm prime dvd lo hi res)⟩
  · exact (List.not_mem_nil (possible_3761 h only hb om hm prime dvd lo hi res)).elim


end ResidualWindowApplication
end Residual3761Certificate

set_option maxHeartbeats 12000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn z hz hzs hs hm k hk r hr hdiv
  have honly : Residual3761Certificate.MixedResidual.Supported n := by
    intro q hq h2 hsq
    have qz := (hs q).mp ⟨hq, h2, hsq⟩
    subst q
    simpa [Residual3761Certificate.MixedResidual.IsExceptional] using hzs
  have binary : padicValNat 2 n = 2 * (padicValNat 2 n / 2) := by omega
  have odd : Odd (padicValNat 2 n / 2) := by
    refine ⟨padicValNat 2 n / 4, ?_⟩
    omega
  have window := Residual3761Certificate.ResidualWindowApplication.cofactor_prime_window
    (n := n) (m := padicValNat 2 n / 2) (p := 3761) (k := k)
    hn honly binary odd (Or.inr rfl) hk r hr hdiv
  rcases window with ⟨hfalse, _⟩ | high <;> omega
