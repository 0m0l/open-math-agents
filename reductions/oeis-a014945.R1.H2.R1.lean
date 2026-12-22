import OMAReductions.R_oeis_a014945_R1
import Mathlib

/-!
# A014945: order chains and cyclotomic values

Thomas Ordowski conjectured that (4^k - 1)/k is squarefree whenever k is a
positive divisor of 4^k - 1. The parent reduction (by @timehub-uk)
separates Wieferich primes dividing k from those outside k. Both branches
imply the full squarefreeness conjecture, as one can move the exponent while
retaining the same offending prime square.

The order chain starting at n determines whether n divides any admissible
exponent. Once an even term appears there is no such exponent. Otherwise
the chain reaches 1, and its lcm is the divisibility-minimal witness.
Every odd term greater than one shrinks by more than a factor of two.

The two remaining obligations are squarefreeness of the values at 2 of
cyclotomic polynomials at the admissible-chain indices n and 2n. Both
necessity and sufficiency are proved. The valuation and lcm identities
for the quotient normalized by gcd hold at all positive indices.
-/

namespace Ord29
open OMA.R_oeis_a014945_R1

theorem raw_valuation {k p : ℕ} (hk : 0 < k)
    (hp : p.Prime) (hn : p ∣ 4 ^ k - 1) :
    padicValNat p (4 ^ k - 1) = padicValNat p (2 ^ (p - 1) - 1) + padicValNat p k := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 4 ^ k := (by norm_num : (2 : ℕ) ∣ 4).trans (dvd_pow_self 4 hk.ne')
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
    omega
  have := Fact.mk hp
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  set N := 4 ^ k - 1 with hN
  have hpN : p ∣ N := hn
  have hp4 : ¬ p ∣ 4 := by
    intro h
    have : p ∣ 2 ^ 2 := by norm_num; exact h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow this))
  -- `g = gcd(k, p - 1)` and `p ∣ 4 ^ g - 1`.
  set g := Nat.gcd k (p - 1) with hg
  have h4ne : (4 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((4 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    exact hp4 ((ZMod.natCast_eq_zero_iff _ _).1 h')
  have hg1 : (4 : ZMod p) ^ g = 1 :=
    pow_gcd_eq_one.2 ⟨four_pow_eq_one hpN, ZMod.pow_card_sub_one_eq_one h4ne⟩
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hk
  have hpg : p ∣ 4 ^ g - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
    push_cast
    rw [hg1, sub_self]
  have hgp : ¬ p ∣ g := by
    intro h
    have hle : g ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.gcd_dvd_right _ _)
    have := Nat.le_of_dvd hg0 h
    omega
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_left k (p - 1)
  have hm0 : m ≠ 0 := by
    rintro rfl
    omega
  -- Lifting the exponent.
  have hlte : padicValNat p N = padicValNat p (4 ^ g - 1) + padicValNat p m := by
    have h := padicValNat.pow_sub_pow (p := p) hpodd (x := 4 ^ g) (y := 1)
      (Nat.one_lt_pow hg0.ne' (by norm_num)) hpg
      (fun h => hp4 (hp.dvd_of_dvd_pow h)) hm0
    rw [one_pow, ← pow_mul, ← hm] at h
    exact h
  have hvk : padicValNat p k = padicValNat p m := by
    have hk' : k = g * m := hm
    rw [hk', padicValNat.mul hg0.ne' hm0, padicValNat.eq_zero_of_not_dvd hgp, zero_add]
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_right k (p - 1)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have ht0 : t ≠ 0 := by rintro rfl; omega
  have hpt : ¬ p ∣ t := by
    intro hd
    have hd' : p ∣ p - 1 := by rw [ht]; exact dvd_mul_of_dvd_right hd _
    have hle := Nat.le_of_dvd hp1 hd'
    omega
  have hlt := padicValNat.pow_sub_pow (p := p) hpodd (x := 4 ^ g) (y := 1)
    (Nat.one_lt_pow hg0.ne' (by norm_num)) hpg
    (fun h => hp4 (hp.dvd_of_dvd_pow h)) ht0
  rw [one_pow, ← pow_mul, ← ht, padicValNat.eq_zero_of_not_dvd hpt, add_zero] at hlt
  have hfac : 4 ^ (p - 1) - 1 = (2 ^ (p - 1) - 1) * (2 ^ (p - 1) + 1) := by
    have e : 4 ^ (p - 1) = 2 ^ (p - 1) * 2 ^ (p - 1) := by
      rw [← mul_pow]; norm_num
    obtain ⟨b, hb⟩ : ∃ b, 2 ^ (p - 1) = b + 1 := ⟨2 ^ (p - 1) - 1, by
      have := @Nat.one_le_two_pow (p - 1); omega⟩
    rw [e, hb, show (b + 1) * (b + 1) = (b * b + 2 * b) + 1 by ring, Nat.add_sub_cancel,
      Nat.add_sub_cancel]
    ring
  have hplus : ¬ p ∣ 2 ^ (p - 1) + 1 := by
    intro h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
        ((ZMod.natCast_eq_zero_iff _ _).1 h'))
    have h0 : ((2 ^ (p - 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    push_cast at h0
    rw [ZMod.pow_card_sub_one_eq_one h2ne] at h0
    have : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      rw [← h0]
      norm_num
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff _ _).1 this))
  have hminus : 2 ^ (p - 1) - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hp1.ne' (by norm_num))).ne'
  rw [hlte, hvk, ← hlt, hfac, padicValNat.mul hminus (Nat.succ_ne_zero _),
    padicValNat.eq_zero_of_not_dvd hplus, add_zero]

theorem exact_valuation {k p : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1)
    (hp : p.Prime) (hn : p ∣ 4 ^ k - 1) :
    padicValNat p ((4 ^ k - 1) / k) = padicValNat p (2 ^ (p - 1) - 1) := by
  have := Fact.mk hp
  set N := 4 ^ k - 1 with hN
  have hN1 : 1 < 4 ^ k := Nat.one_lt_pow hk.ne' (by norm_num)
  have hN0 : N ≠ 0 := by omega
  have hQ : N / k * k = N := Nat.div_mul_cancel hkd
  have hQ0 : N / k ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hQ
    exact hN0 hQ.symm
  have hvN : padicValNat p N = padicValNat p (N / k) + padicValNat p k := by
    rw [← padicValNat.mul hQ0 hk.ne', hQ]
  have hraw := raw_valuation hk hp hn
  exact Nat.add_right_cancel (hvN.symm.trans hraw)

theorem pow_dvd_iff {k p : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1)
    (hp : p.Prime) (hn : p ∣ 4 ^ k - 1) (r : ℕ) :
    p ^ r ∣ (4 ^ k - 1) / k ↔ p ^ r ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have hQ : (4 ^ k - 1) / k ≠ 0 := by
    intro h
    have he := Nat.div_mul_cancel hkd
    rw [h, zero_mul] at he
    have hN : 1 < 4 ^ k := Nat.one_lt_pow hk.ne' (by norm_num)
    omega
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hminus : 2 ^ (p - 1) - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hp1.ne' (by norm_num))).ne'
  rw [padicValNat_dvd_iff_le hQ, padicValNat_dvd_iff_le hminus, exact_valuation hk hkd hp hn]

theorem wieferich_sq {k p : ℕ} (hk : 0 < k) (hkd : k ∣ 4 ^ k - 1)
    (hp : p.Prime) (hn : p ∣ 4 ^ k - 1) :
    p ^ 2 ∣ (4 ^ k - 1) / k ↔ p ^ 2 ∣ 2 ^ (p - 1) - 1 :=
  pow_dvd_iff hk hkd hp hn 2

end Ord29

namespace Ord29

theorem normalized_pos {n : ℕ} (hn : 0 < n) :
    0 < (4 ^ n - 1) / Nat.gcd n (4 ^ n - 1) :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by norm_num)))
    (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left _ hn)

theorem normalized_valuation {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hd : p ∣ 4 ^ n - 1) :
    padicValNat p ((4 ^ n - 1) / Nat.gcd n (4 ^ n - 1)) =
      padicValNat p (2 ^ (p - 1) - 1) := by
  have hN : 4 ^ n - 1 ≠ 0 := (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by norm_num))).ne'
  rw [← Nat.factorization_def _ hp, Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Nat.factorization_gcd hn.ne' hN, Finsupp.tsub_apply, Finsupp.inf_apply,
    Nat.factorization_def _ hp, Nat.factorization_def _ hp, raw_valuation hn hp hd]
  simp

theorem normalized_factorization {n p : ℕ} (hn : 0 < n) (hp : p.Prime) :
    Nat.factorization ((4 ^ n - 1) / Nat.gcd n (4 ^ n - 1)) p =
      if p ∣ 4 ^ n - 1 then padicValNat p (2 ^ (p - 1) - 1) else 0 := by
  split
  · rename_i hd
    exact (Nat.factorization_def _ hp).trans (normalized_valuation hn hp hd)
  · rename_i hd
    exact Nat.factorization_eq_zero_of_not_dvd fun h =>
      hd (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))

theorem normalized_gcd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nat.gcd ((4 ^ m - 1) / Nat.gcd m (4 ^ m - 1))
      ((4 ^ n - 1) / Nat.gcd n (4 ^ n - 1)) =
    (4 ^ Nat.gcd m n - 1) / Nat.gcd (Nat.gcd m n) (4 ^ Nat.gcd m n - 1) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  apply Nat.factorization_inj (Nat.gcd_pos_of_pos_left _ (normalized_pos hm)).ne'
    (normalized_pos hg).ne'
  ext p
  by_cases hp : p.Prime
  · have he (k : ℕ) : p ∣ 4 ^ k - 1 ↔ (4 : ZMod p) ^ k = 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast
      exact sub_eq_zero
    rw [Nat.factorization_gcd (normalized_pos hm).ne' (normalized_pos hn).ne',
      Finsupp.inf_apply, normalized_factorization hm hp, normalized_factorization hn hp,
      normalized_factorization hg hp]
    simp only [he, pow_gcd_eq_one]
    by_cases h₁ : (4 : ZMod p) ^ m = 1 <;> by_cases h₂ : (4 : ZMod p) ^ n = 1 <;> simp [h₁, h₂]
  · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem normalized_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : m ∣ n) :
    (4 ^ m - 1) / Nat.gcd m (4 ^ m - 1) ∣
      (4 ^ n - 1) / Nat.gcd n (4 ^ n - 1) := by
  rw [← Nat.gcd_eq_left_iff_dvd, normalized_gcd hm hn, Nat.gcd_eq_left_iff_dvd.mpr h]

end Ord29

namespace Ord29
open Polynomial

private lemma abspow (d : ℕ) : ((2 : ℤ)^d - 1).natAbs = 2^d - 1 := by
  rw [← Int.natAbs_natCast (2^d - 1), Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  simp

private lemma phi_prod {d : ℕ} (hd : 0 < d) :
    ∏ i ∈ d.divisors, (eval 2 (cyclotomic i ℤ)).natAbs = 2^d - 1 := by
  have h := congrArg (evalRingHom (2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
  rw [map_prod, map_sub, map_pow, map_one, coe_evalRingHom, eval_X] at h
  exact (map_prod Int.natAbsHom (fun i => eval 2 (cyclotomic i ℤ)) d.divisors).symm.trans
    ((congrArg Int.natAbs h).trans (abspow d))

lemma cyclo_dvd_pow_sub_one {d : ℕ} (hd : 0 < d) : (eval 2 (cyclotomic d ℤ)).natAbs ∣ 2^d - 1 := by
  rw [← phi_prod hd]
  exact Finset.dvd_prod_of_mem (fun i => (eval 2 (cyclotomic i ℤ)).natAbs) (Nat.mem_divisors.mpr ⟨dvd_refl _, hd.ne'⟩)

lemma ord_iff (p d : ℕ) : orderOf (2 : ZMod p) ∣ d ↔ p ∣ 2^d - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff, Nat.cast_sub
    (Nat.one_le_pow _ _ (by norm_num))]
  simp [sub_eq_zero]

lemma cyclo_ord_pow_iff {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ho : orderOf (2 : ZMod p) = d) (r : ℕ) :
    p^r ∣ (eval 2 (cyclotomic d ℤ)).natAbs ↔ p^r ∣ 2^d - 1 := by
  refine ⟨fun h => h.trans (cyclo_dvd_pow_sub_one hd), fun h => ?_⟩
  rw [← phi_prod hd, ← Nat.insert_self_properDivisors hd.ne',
    Finset.prod_insert Nat.self_notMem_properDivisors] at h
  refine hp.prime.pow_dvd_of_dvd_mul_right r ?_ h
  intro hb
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => (eval 2 (cyclotomic i ℤ)).natAbs)).mp hb
  obtain ⟨hid, hil⟩ := Nat.mem_properDivisors.mp hi
  have hi0 := Nat.pos_of_dvd_of_pos hid hd
  have hh := (ord_iff p i).mpr (hpi.trans (cyclo_dvd_pow_sub_one hi0))
  rw [ho] at hh
  exact hil.not_ge (Nat.le_of_dvd hi0 hh)

private lemma step_dvd {m d : ℕ} (hm : m ∈ d.properDivisors) :
    (2^m - 1) * (eval 2 (cyclotomic d ℤ)).natAbs ∣ 2^d - 1 := by
  have h := map_dvd (evalRingHom (2 : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hm)
  simp only [map_mul, map_sub, map_pow, map_one, coe_evalRingHom, eval_X] at h
  simpa only [Int.natAbs_mul, abspow] using Int.natAbs_dvd_natAbs.mpr h

theorem cyclo_sq_iff {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 0 < d) :
    p ^ 2 ∣ (eval 2 (cyclotomic d ℤ)).natAbs ↔
      orderOf (2 : ZMod p) = d ∧ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have hn : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hz : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  have hf := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have ho := Nat.pos_of_dvd_of_pos hf hp1
  have lte (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : orderOf (2 : ZMod p) ∣ a) :
      padicValNat p (2^(a*b)-1) = padicValNat p (2^a-1) + padicValNat p b := by
    simpa only [one_pow, ← pow_mul] using padicValNat.pow_sub_pow (p := p)
      (hp.odd_of_ne_two hp2) (x := 2^a) (y := 1) (Nat.one_lt_pow ha.ne' (by norm_num))
      ((ord_iff p a).mp h) (fun h => hn (hp.dvd_of_dvd_pow h)) hb.ne'
  have nz (a : ℕ) (ha : 0 < a) : 2^a - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' (by norm_num))).ne'
  have final (he : orderOf (2 : ZMod p) = d) :
      p^2 ∣ (eval 2 (cyclotomic d ℤ)).natAbs ↔ p^2 ∣ 2^(p-1) - 1 := by
    rw [cyclo_ord_pow_iff hp hd he 2, padicValNat_dvd_iff_le (nz d hd), padicValNat_dvd_iff_le (nz _ hp1)]
    rw [he] at hf
    obtain ⟨b, hb⟩ := hf
    have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (by rw [hb]; exact dvd_mul_left _ _) hp1
    have hnb : ¬ p ∣ b := by
      intro h
      have hh : p ∣ p-1 := by rw [hb]; exact dvd_mul_of_dvd_right h _
      have := Nat.le_of_dvd hp1 hh
      omega
    rw [hb, lte d b hd hb0 (dvd_of_eq he), padicValNat.eq_zero_of_not_dvd hnb, add_zero]
  refine ⟨fun h => ?_, fun ⟨he,h⟩ => (final he).mpr h⟩
  suffices he : orderOf (2 : ZMod p) = d from ⟨he, (final he).mp h⟩
  have hdiv := (ord_iff p d).mpr (((dvd_pow_self p (by decide : 2 ≠ 0)).trans h).trans (cyclo_dvd_pow_sub_one hd))
  obtain ⟨b,hb⟩ := hdiv
  by_contra hne
  obtain ⟨q,hq,c,hc⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by
    intro h1
    rw [h1, mul_one] at hb
    exact hne hb.symm)
  let m := orderOf (2 : ZMod p) * c
  have hdm : d = m*q := by rw [hb,hc,mul_comm q,← mul_assoc]
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (by rw [hdm]; exact dvd_mul_right _ _) hd
  have hm' : m ∈ d.properDivisors := by
    rw [Nat.mem_properDivisors,hdm]
    exact ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hm⟩
  have hv : p^(padicValNat p (2^m-1) + 2) ∣ 2^d - 1 := by
    rw [pow_add]
    exact (mul_dvd_mul pow_padicValNat_dvd h).trans (step_dvd hm')
  have hv' := (padicValNat_dvd_iff_le (nz d hd)).mp hv
  rw [hdm,lte m q hm hq.pos (dvd_mul_right _ _)] at hv'
  have hqv : padicValNat p q ≤ 1 := by
    by_cases he : p = q
    · rw [← he, padicValNat_self]
    · have := Fact.mk hq
      rw [padicValNat_primes he]
      decide
  omega

end Ord29

namespace Ord29
open Polynomial

theorem cyclo_order_fermat {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 0 < d)
    (ho : orderOf (2 : ZMod p) = d) (r : ℕ) :
    p ^ r ∣ (eval 2 (cyclotomic d ℤ)).natAbs ↔ p ^ r ∣ 2 ^ (p - 1) - 1 := by
  have := Fact.mk hp
  have hn : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hz : (2 : ZMod p) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hn)
  have hf := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have nz (a : ℕ) (ha : 0 < a) : 2^a - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' (by norm_num))).ne'
  rw [cyclo_ord_pow_iff hp hd ho r, padicValNat_dvd_iff_le (nz d hd),
    padicValNat_dvd_iff_le (nz _ hp1)]
  rw [ho] at hf
  obtain ⟨b, hb⟩ := hf
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos (by rw [hb]; exact dvd_mul_left _ _) hp1
  have hnb : ¬ p ∣ b := by
    intro h
    have hh : p ∣ p-1 := by rw [hb]; exact dvd_mul_of_dvd_right h _
    have := Nat.le_of_dvd hp1 hh
    omega
  have h := padicValNat.pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) (x := 2^d) (y := 1)
    (Nat.one_lt_pow hd.ne' (by norm_num)) ((ord_iff p d).mp (dvd_of_eq ho))
    (fun h => hn (hp.dvd_of_dvd_pow h)) hb0.ne'
  rw [one_pow, ← pow_mul, ← hb, padicValNat.eq_zero_of_not_dvd hnb, add_zero] at h
  rw [h]

theorem normalized_lcm {n : ℕ} (hn : 0 < n) :
    (4 ^ n - 1) / Nat.gcd n (4 ^ n - 1) =
      (2 * n).divisors.lcm (fun d => (eval 2 (cyclotomic d ℤ)).natAbs) := by
  have hn2 : 0 < 2 * n := by omega
  have he : 2 ^ (2 * n) - 1 = 4 ^ n - 1 := by rw [pow_mul]; norm_num
  have odd {p : ℕ} (hd : p ∣ 4 ^ n - 1) : p ≠ 2 := by
    rintro rfl
    have h4 : 2 ∣ 4 ^ n := (by norm_num : (2 : ℕ) ∣ 4).trans (dvd_pow_self 4 hn.ne')
    have h1 : 1 ≤ 4 ^ n := Nat.one_le_pow _ _ (by norm_num)
    omega
  have transfer {p : ℕ} (hp : p.Prime) (hd : p ∣ 4 ^ n - 1) (r : ℕ) :
      p ^ r ∣ (4 ^ n - 1) / Nat.gcd n (4 ^ n - 1) ↔ p ^ r ∣ 2 ^ (p - 1) - 1 := by
    have := Fact.mk hp
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have nz : 2 ^ (p - 1) - 1 ≠ 0 :=
      (Nat.sub_pos_of_lt (Nat.one_lt_pow hp1.ne' (by norm_num))).ne'
    rw [padicValNat_dvd_iff_le (normalized_pos hn).ne', padicValNat_dvd_iff_le nz,
      normalized_valuation hn hp hd]
  apply Nat.dvd_antisymm
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hr
    by_cases h0 : r = 0
    · simp [h0]
    have hd := ((dvd_pow_self p h0).trans hr).trans
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    have ho := (ord_iff p (2*n)).mpr (he.symm ▸ hd)
    have hd0 := Nat.pos_of_dvd_of_pos ho hn2
    exact ((cyclo_order_fermat hp (odd hd) hd0 rfl r).mpr ((transfer hp hd r).mp hr)).trans
      (Finset.dvd_lcm (Nat.mem_divisors.mpr ⟨ho, hn2.ne'⟩))
  · apply Finset.lcm_dvd
    intro d hd
    have hdv := (Nat.mem_divisors.mp hd).1
    have hd0 := Nat.pos_of_dvd_of_pos hdv hn2
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p r hp hr
    by_cases h0 : r = 0
    · simp [h0]
    have hpn : p ∣ 4 ^ n - 1 := by
      rw [← he]
      exact (((dvd_pow_self p h0).trans hr).trans (cyclo_dvd_pow_sub_one hd0)).trans
        (Nat.pow_sub_one_dvd_pow_sub_one 2 hdv)
    rw [transfer hp hpn r]
    by_cases h2 : 2 ≤ r
    · have ho := ((cyclo_sq_iff hp (odd hpn) hd0).mp ((pow_dvd_pow p h2).trans hr)).1
      exact (cyclo_order_fermat hp (odd hpn) hd0 ho r).mp hr
    · have := Fact.mk hp
      have hne : ¬ p ∣ 2 := fun h => odd hpn ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
      have hz : (2 : ZMod p) ≠ 0 := by
        simpa using (mt (ZMod.natCast_eq_zero_iff 2 p).mp hne)
      rw [show r = 1 by omega, pow_one, ← ord_iff]
      exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)

end Ord29

namespace Ord29

lemma order_iff {n k : ℕ} : orderOf (4 : ZMod n) ∣ k ↔ n ∣ 4 ^ k - 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
  push_cast
  exact sub_eq_zero.symm

lemma order_bounds {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    0 < orderOf (4 : ZMod n) ∧ orderOf (4 : ZMod n) < n := by
  have hc : Nat.Coprime 4 n := (Nat.coprime_two_left.mpr ho).pow_left 2
  have hd : orderOf (4 : ZMod n) ∣ Nat.totient n := by
    rw [orderOf_dvd_iff_pow_eq_one]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hc)
  have hp := Nat.totient_pos.mpr (show 0 < n by omega)
  exact ⟨Nat.pos_of_dvd_of_pos hd hp, (Nat.le_of_dvd hp hd).trans_lt (Nat.totient_lt n hn)⟩

lemma iter_dvd {n k : ℕ} (hk : k ∣ 4 ^ k - 1) (hn : n ∣ k) (j : ℕ) :
    (fun m : ℕ => orderOf (4 : ZMod m))^[j] n ∣ k := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact order_iff.mpr (ih.trans hk)

lemma chain_end {n r : ℕ} (hn : 0 < n) (hr : n ≤ r)
    (ho : ∀ j ≤ r, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) :
    (fun m : ℕ => orderOf (4 : ZMod m))^[r] n = 1 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : n = 1
    · subst n
      have h1 : orderOf (4 : ZMod 1) = 1 :=
        Nat.eq_one_of_dvd_one (order_iff.mpr (one_dvd _))
      exact Function.iterate_fixed h1 (r + 1)
    obtain ⟨hp, hl⟩ := order_bounds (show 1 < n by omega) (ho 0 (Nat.zero_le _))
    exact ih hp (by omega) (fun j hj => ho (j + 1) (by omega))

lemma chain_lcm {n : ℕ} (hn : 0 < n)
    (ho : ∀ j ≤ n, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) :
    let t := (Finset.range (n + 1)).lcm (fun j => (fun m : ℕ => orderOf (4 : ZMod m))^[j] n)
    0 < t ∧ t ∣ 4 ^ t - 1 ∧ n ∣ t ∧ ∀ k : ℕ, k ∣ 4 ^ k - 1 → n ∣ k → t ∣ k := by
  let f := fun m : ℕ => orderOf (4 : ZMod m)
  let t := (Finset.range (n + 1)).lcm (fun j => f^[j] n)
  have hd (j : ℕ) (hj : j ≤ n) : f^[j] n ∣ t :=
    Finset.dvd_lcm (f := fun j => f^[j] n) (Finset.mem_range.mpr (by omega))
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_), Finset.lcm_dvd ?_,
    hd 0 (Nat.zero_le _), fun k hk hnk => Finset.lcm_dvd (fun j _ => iter_dvd hk hnk j)⟩
  · intro j hj
    obtain ⟨a, ha⟩ := ho j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [ha]
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases he : j = n
    · subst j
      rw [chain_end hn le_rfl ho]
      exact one_dvd _
    apply order_iff.mp
    have h := hd (j + 1) (by omega)
    rw [Function.iterate_succ_apply'] at h
    exact h

lemma chain_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, 0 < k ∧ k ∣ 4 ^ k - 1 ∧ n ∣ k) ↔
      ∀ j ≤ n, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n) := by
  constructor
  · rintro ⟨k, hp, hk, hnk⟩ j _
    have ho : Odd k := Nat.not_even_iff_odd.mp (fun he =>
      OMA.R_oeis_a014945_R1.odd_of_dvd hp hk (even_iff_two_dvd.mp he))
    exact ho.of_dvd_nat (iter_dvd hk hnk j)
  · intro ho
    obtain ⟨hp, hk, hnk, _⟩ := chain_lcm hn ho
    exact ⟨_, hp, hk, hnk⟩

end Ord29

namespace Ord29

lemma order_half {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    2 * orderOf (4 : ZMod n) < n := by
  have h2 : 2 < n := by obtain ⟨a, ha⟩ := ho; omega
  obtain ⟨k, hk⟩ := Nat.totient_even h2
  have hp := Nat.totient_pos.mpr (show 0 < n by omega)
  have hl := Nat.totient_lt n hn
  have hd : orderOf (4 : ZMod n) ∣ k := by
    rw [orderOf_dvd_iff_pow_eq_one, show (4 : ZMod n) = 2 ^ 2 by norm_num, ← pow_mul,
      show 2 * k = n.totient by omega]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho))
  have := Nat.le_of_dvd (show 0 < k by omega) hd
  omega

lemma short_chain_end {n r : ℕ} (hn : 0 < n) (hr : n < 2 ^ (r + 1))
    (ho : ∀ j ≤ r, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) :
    (fun m : ℕ => orderOf (4 : ZMod m))^[r] n = 1 := by
  induction r generalizing n with
  | zero => change n < 2 at hr; change n = 1; omega
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    by_cases he : n = 1
    · subst n
      have h1 : orderOf (4 : ZMod 1) = 1 :=
        Nat.eq_one_of_dvd_one (order_iff.mpr (one_dvd _))
      exact Function.iterate_fixed h1 (r + 1)
    obtain ⟨hp, hl⟩ := order_bounds (show 1 < n by omega) (ho 0 (Nat.zero_le _))
    have hh := order_half (show 1 < n by omega) (ho 0 (Nat.zero_le _))
    rw [pow_succ] at hr
    exact ih hp (by omega) (fun j hj => ho (j + 1) (by omega))

lemma short_chain_lcm {n : ℕ} (hn : 0 < n)
    (ho : ∀ j ≤ n.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) :
    let t := (Finset.range (n.log2 + 1)).lcm (fun j => (fun m : ℕ => orderOf (4 : ZMod m))^[j] n)
    0 < t ∧ t ∣ 4 ^ t - 1 ∧ n ∣ t ∧ ∀ k : ℕ, k ∣ 4 ^ k - 1 → n ∣ k → t ∣ k := by
  let f := fun m : ℕ => orderOf (4 : ZMod m)
  let t := (Finset.range (n.log2 + 1)).lcm (fun j => f^[j] n)
  have hd (j : ℕ) (hj : j ≤ n.log2) : f^[j] n ∣ t :=
    Finset.dvd_lcm (f := fun j => f^[j] n) (Finset.mem_range.mpr (by omega))
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_), Finset.lcm_dvd ?_,
    hd 0 (Nat.zero_le _), fun k hk hnk => Finset.lcm_dvd (fun j _ => iter_dvd hk hnk j)⟩
  · intro j hj
    obtain ⟨a, ha⟩ := ho j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    rw [ha]
    omega
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    by_cases he : j = n.log2
    · subst j
      rw [short_chain_end hn Nat.lt_log2_self ho]
      exact one_dvd _
    apply order_iff.mp
    have h := hd (j + 1) (by omega)
    rw [Function.iterate_succ_apply'] at h
    exact h

lemma short_chain_iff {n : ℕ} (hn : 0 < n) :
    (∃ k : ℕ, 0 < k ∧ k ∣ 4 ^ k - 1 ∧ n ∣ k) ↔
      ∀ j ≤ n.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n) := by
  constructor
  · rintro ⟨k, hp, hk, hnk⟩ j _
    have ho : Odd k := Nat.not_even_iff_odd.mp (fun he =>
      OMA.R_oeis_a014945_R1.odd_of_dvd hp hk (even_iff_two_dvd.mp he))
    exact ho.of_dvd_nat (iter_dvd hk hnk j)
  · intro ho
    obtain ⟨hp, hk, hnk, _⟩ := short_chain_lcm hn ho
    exact ⟨_, hp, hk, hnk⟩

end Ord29

namespace Ord29

theorem prime_free_bridge {p k : ℕ} (hp : p.Prime) (hpk : p ∣ k)
    (hk : 0 < k) (hgoodk : k ∣ 4 ^ k - 1) :
    ∃ t : ℕ, 0 < t ∧ t ∣ 4 ^ t - 1 ∧ ¬ p ∣ t ∧ p ∣ 4 ^ t - 1 := by
  have ho : Odd k := by
    apply Odd.of_dvd_nat _ hgoodk
    have he : 2 ∣ (4 : ℕ) ^ k := dvd_pow (by decide) hk.ne'
    rw [Nat.odd_iff]
    have ha : 0 < (4 : ℕ) ^ k := by positivity
    omega
  have aux (n : ℕ) (hn : n < p) (hd : n ∣ k) :
      ∃ t : ℕ, 0 < t ∧ t ∣ 4 ^ t - 1 ∧ ¬ p ∣ t ∧ n ∣ t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hn0 := Nat.pos_of_dvd_of_pos hd hk
      by_cases h1 : n = 1
      · subst n
        exact ⟨1, by decide, one_dvd _, hp.not_dvd_one, dvd_refl _⟩
      obtain ⟨_, hlt⟩ := order_bounds (n := n) (by omega) (ho.of_dvd_nat hd)
      obtain ⟨s, hs, hgood, hfree, hes⟩ :=
        ih _ hlt (hlt.trans hn) (order_iff.mpr (hd.trans hgoodk))
      have hnL := Nat.dvd_lcm_left n s
      have hsL := Nat.dvd_lcm_right n s
      refine ⟨Nat.lcm n s, Nat.lcm_pos hn0 hs, Nat.lcm_dvd ?_ ?_, ?_, hnL⟩
      · exact order_iff.mp (hes.trans hsL)
      · exact order_iff.mp ((order_iff.mpr hgood).trans hsL)
      · intro hdL
        exact (hp.dvd_or_dvd (hdL.trans (Nat.lcm_dvd_mul n s))).elim
          (fun hpn => (not_le.mpr hn) (Nat.le_of_dvd hn0 hpn)) hfree
  obtain ⟨_, hlt⟩ := order_bounds hp.one_lt (ho.of_dvd_nat hpk)
  obtain ⟨t, ht, hg, hf, he⟩ := aux _ hlt (order_iff.mpr (hpk.trans hgoodk))
  exact ⟨t, ht, hg, hf, order_iff.mp he⟩

end Ord29

namespace Ord29

private lemma family_dvd {a b : ℕ} (h : a ∣ b) : 4 ^ a - 1 ∣ 4 ^ b - 1 := by
  obtain ⟨m, rfl⟩ := h
  simpa only [one_pow, ← pow_mul] using Nat.sub_dvd_pow_sub_pow (4 ^ a) 1 m

lemma three_power_admissible (r : ℕ) : 3 ^ r ∣ 4 ^ (3 ^ r) - 1 := by
  have hp : Nat.Prime 3 := by norm_num
  have := Fact.mk hp
  have ht : 0 < 3 ^ r := by positivity
  have hn : 3 ∣ 4 ^ (3 ^ r) - 1 :=
    (show 3 ∣ 4 ^ 1 - 1 by norm_num).trans (family_dvd (one_dvd _))
  have h0 : 4 ^ (3 ^ r) - 1 ≠ 0 :=
    (Nat.sub_pos_of_lt (Nat.one_lt_pow ht.ne' (by norm_num))).ne'
  apply (padicValNat_dvd_iff_le h0).2
  rw [raw_valuation ht hp hn]
  exact le_trans ((padicValNat_dvd_iff_le ht.ne').1 (dvd_refl _)) (Nat.le_add_left _ _)

theorem unbounded_both {p t : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ht : 0 < t)
    (htd : t ∣ 4 ^ t - 1) (hpt : ¬ p ∣ t) (hn : p ∣ 4 ^ t - 1)
    (hw : p ^ 2 ∣ 2 ^ (p - 1) - 1) (B : ℕ) :
    (∃ k : ℕ, B < k ∧ k ∣ 4 ^ k - 1 ∧ ¬ p ∣ k ∧ p ^ 2 ∣ (4 ^ k - 1) / k) ∧
    (∃ k : ℕ, B < k ∧ k ∣ 4 ^ k - 1 ∧ p ∣ k ∧ p ^ 2 ∣ (4 ^ k - 1) / k) := by
  let k := Nat.lcm t (3 ^ B)
  have hk : 0 < k := Nat.lcm_pos ht (by positivity)
  have htk : t ∣ k := Nat.dvd_lcm_left _ _
  have h3k : 3 ^ B ∣ k := Nat.dvd_lcm_right _ _
  have hBk : B < k := (Nat.lt_two_pow_self).trans_le
    ((Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) B).trans (Nat.le_of_dvd hk h3k))
  have hkd : k ∣ 4 ^ k - 1 := Nat.lcm_dvd (htd.trans (family_dvd htk))
    ((three_power_admissible B).trans (family_dvd h3k))
  have hpk : p ∣ 4 ^ k - 1 := hn.trans (family_dvd htk)
  have hnot : ¬ p ∣ k := by
    intro h
    have hm : k ∣ t * 3 ^ B := Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
    have h3 := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp (h.trans hm)).resolve_left hpt)
    have := Nat.le_of_dvd (by decide : 0 < 3) h3
    omega
  let m := Nat.lcm p k
  have hm : 0 < m := Nat.lcm_pos hp.pos hk
  have hpm : p ∣ m := Nat.dvd_lcm_left _ _
  have hkm : k ∣ m := Nat.dvd_lcm_right _ _
  have hpn := hpk.trans (family_dvd hkm)
  have hmd : m ∣ 4 ^ m - 1 := Nat.lcm_dvd hpn (hkd.trans (family_dvd hkm))
  exact ⟨⟨k, hBk, hkd, hnot, (wieferich_sq hk hkd hp hpk).2 hw⟩,
    ⟨m, hBk.trans_le (Nat.le_of_dvd hm hkm), hmd, hpm, (wieferich_sq hm hmd hp hpn).2 hw⟩⟩

end Ord29

namespace Ord29
open OMA.R_oeis_a014945_R1

/-- Every divisor of an admitted numerator occurs as a divisor of another
admissible exponent. The lcm retains the original exponent. -/
theorem join_divisor {k n : ℕ} (hk : 0 < k) (hkn : k ∣ 4^k-1) (hn : n ∣ 4^k-1) :
    0 < k.lcm n ∧ k.lcm n ∣ 4^(k.lcm n)-1 ∧ n ∣ k.lcm n := by
  have hN : 0 < 4^k-1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hk.ne' (by decide))
  have hD : 4^k-1 ∣ 4^(k.lcm n)-1 :=
    order_iff.mp ((order_iff.mpr (dvd_refl _)).trans (Nat.dvd_lcm_left k n))
  exact ⟨Nat.lcm_pos hk (Nat.pos_of_dvd_of_pos hn hN),
    Nat.lcm_dvd (hkn.trans hD) (hn.trans hD), Nat.dvd_lcm_right k n⟩

/-- The two branches of the parent reduction imply one another. -/
theorem branches_iff : OMA.R_oeis_a014945_R1.H1 ↔ OMA.R_oeis_a014945_R1.H2 := by
  constructor
  · intro h k p hk hd hp h₁ h₂ hw hpk _
    obtain ⟨t,ht,hdt,hfree,hpN⟩ := prime_free_bridge hp hpk hk hd
    exact h t p ht hdt hp h₁ h₂ hw hfree ((wieferich_sq ht hdt hp hpN).mpr hw)
  · intro h k p hk hd hp h₁ h₂ hw _ hsq
    have hpN := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hsq.trans (Nat.div_dvd_of_dvd hd))
    obtain ⟨hpos,hgood,hdiv⟩ := join_divisor hk hd hpN
    exact h _ p hpos hgood hp h₁ h₂ hw hdiv ((wieferich_sq hpos hgood hp (hdiv.trans hgood)).mpr hw)

theorem original_iff_step :
    (∀ k : ℕ, 0 < k → k ∣ 4^k-1 → Squarefree ((4^k-1)/k)) ↔ OMA.R_oeis_a014945_R1.H2 := by
  constructor
  · intro h k p hk hkd hp _ _ _ _
    simpa only [pow_two] using Nat.squarefree_iff_prime_squarefree.mp (h k hk hkd) p hp
  · intro h
    exact OMA.R_oeis_a014945_R1.main (branches_iff.mpr h) h

/-- Testing a Wieferich prime only requires examining its own order chain,
independently of the exponent in any proposed counterexample. -/
theorem step_iff_no_reachable :
    OMA.R_oeis_a014945_R1.H2 ↔ ∀ p : ℕ, p.Prime → p^2 ∣ 2^(p-1)-1 →
      ¬ (∃ k : ℕ, 0 < k ∧ k ∣ 4^k-1 ∧ p ∣ k) := by
  constructor
  · rintro h p hp hw ⟨k,hk,hd,hpK⟩
    have hpN := hpK.trans hd
    have h₁ : p ≠ 1093 := fun e => not_dvd_1093 (odd_of_dvd hk hd) (e ▸ hpN)
    have h₂ : p ≠ 3511 := fun e => not_dvd_3511 hk hd (e ▸ hpN)
    exact h k p hk hd hp h₁ h₂ hw hpK ((wieferich_sq hk hd hp hpN).mpr hw)
  · intro h k p hk hd hp _ _ hw hpK _
    exact h p hp hw ⟨k,hk,hd,hpK⟩

end Ord29

namespace Ord29

private lemma reach_of_order_dvd {a p : ℕ} (h : orderOf (2 : ZMod p) ∣ 2 * 3 ^ a) :
    ∃ k : ℕ, 0 < k ∧ k ∣ 4^k - 1 ∧ p ∣ k := by
  have he := orderOf_dvd_iff_pow_eq_one.mp h
  rw [pow_mul, show (2 : ZMod p)^2 = 4 by norm_num] at he
  exact ⟨_, join_divisor (by positivity) (three_power_admissible a)
    (order_iff.mp (orderOf_dvd_iff_pow_eq_one.mpr he))⟩

theorem both_signs {a : ℕ} (ha : 2 ≤ a) :
    (∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 3^a ∧
      ∃ k : ℕ, 0 < k ∧ k ∣ 4^k - 1 ∧ p ∣ k) ∧
    (∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = 2 * 3^a ∧
      ∃ k : ℕ, 0 < k ∧ k ∣ 4^k - 1 ∧ p ∣ k) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' ha
  let x : ℕ := 2 ^ (3 ^ (b+1))
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ 3 ^ (b+1) from Nat.le_self_pow (by omega) _)
  have hx3 : (x : ZMod 3) = -1 := by
    dsimp [x]
    rw [Nat.cast_pow, show ((2 : ℕ) : ZMod 3) = -1 by decide]
    exact (show Odd ((3 : ℕ)^(b+1)) from (by decide : Odd (3 : ℕ)).pow).neg_one_pow
  have hm : 3 ∣ x + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by simp [hx3])
  obtain ⟨y, hy⟩ := hm
  obtain ⟨z, hz⟩ : ∃ z : ℕ, x = 3*z + 2 := ⟨y-1, by omega⟩
  have hz0 : 0 < z := by omega
  have h3 : Nat.Prime 3 := by decide
  let : Fact (Nat.Prime 3) := ⟨h3⟩
  have nz (p : ℕ) (hp : p.Prime) (hne : p ≠ 3) : (3 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hp h3).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 3 p).mp h
  constructor
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show x^2+x+1 ≠ 1 by nlinarith)
    have hne : p ≠ 3 := by
      rintro rfl
      rw [hz, show (3*z+2)^2+(3*z+2)+1 = 3*(3*z^2+5*z+2)+1 by ring] at hpd
      omega
    have h : (x : ZMod p)^2 + x + 1 = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    have ho : orderOf (2 : ZMod p) = 3 ^ (b+2) := by
      apply orderOf_eq_prime_pow (n := b+1)
      · intro he
        have he' : (x : ZMod p) = 1 := by simpa [x] using he
        rw [he'] at h
        exact nz p hp hne (by linear_combination h)
      · rw [pow_succ 3 (b+1), pow_mul]
        have he : (x : ZMod p)^3 = 1 := by linear_combination ((x : ZMod p)-1)*h
        simpa [x] using he
    exact ⟨p,hp,ho,reach_of_order_dvd (a := b+2) (ho ▸ dvd_mul_left _ _)⟩
  · obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show 3*z^2+3*z+1 ≠ 1 by nlinarith)
    have hne : p ≠ 3 := by rintro rfl; omega
    have hp2 : p ≠ 2 := by
      rintro rfl
      have he : Even (z*(z+1)) := Nat.even_mul_succ_self z
      obtain ⟨t,ht⟩ := he
      rw [show 3*z^2+3*z+1 = 3*(z*(z+1))+1 by ring, ht] at hpd
      omega
    have h : (x : ZMod p)^2 - x + 1 = 0 := by
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
      rw [hz]
      push_cast at hh ⊢
      linear_combination 3*hh
    have hc : (2 : ZMod p)^(3^(b+2)) = -1 := by
      rw [pow_succ 3 (b+1), pow_mul]
      have he : (x : ZMod p)^3 = -1 := by linear_combination ((x : ZMod p)+1)*h
      simpa [x] using he
    have ho : orderOf (2 : ZMod p) = 2 * 3 ^ (b+2) := by
      apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
      · rw [mul_comm, pow_mul, hc]; norm_num
      intro q hq hqd
      rcases hq.dvd_mul.mp hqd with hq2 | hq3
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
        subst q
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), hc]
        intro he
        have hn : ¬ p ∣ 2 := fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
        apply hn
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        push_cast
        linear_combination -he
      · have := (Nat.prime_dvd_prime_iff_eq hq h3).mp (hq.dvd_of_dvd_pow hq3)
        subst q
        rw [pow_succ 3 (b+1), ← mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 3),
          mul_comm 2, pow_mul]
        intro he
        have he' : (x : ZMod p)^2 = 1 := by simpa [x] using he
        have hx2 : (x : ZMod p) = 2 := by linear_combination he' - h
        rw [hx2] at h
        exact nz p hp hne (by linear_combination h)
    exact ⟨p,hp,ho,reach_of_order_dvd (a := b+2) (dvd_of_eq ho)⟩

end Ord29

namespace Ord29

lemma five_mod_eight_excluded {p k : ℕ} (hp : p.Prime) (hr : p % 8 = 5)
    (hk : 0 < k) (hd : k ∣ 4 ^ k - 1) : ¬ p ∣ 4 ^ k - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have ho : Odd k := Nat.not_even_iff_odd.mp (fun he =>
    OMA.R_oeis_a014945_R1.odd_of_dvd hk hd (even_iff_two_dvd.mp he))
  intro h
  have hx := orderOf_dvd_iff_pow_eq_one.mp (order_iff.mpr h)
  have hs : ((2 : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, show (2 : ZMod p) ^ 2 = 4 by norm_num]
    exact hx
  obtain ⟨a, ha⟩ := ho
  have sq : IsSquare ((2 : ZMod p) ^ k * 2) := by
    refine ⟨2 ^ (a + 1), ?_⟩
    rw [← pow_succ, ← pow_add, show k + 1 = a + 1 + (a + 1) by omega]
  rcases sq_eq_one_iff.mp hs with h1 | h1
  · rw [h1, one_mul] at sq
    have := (ZMod.exists_sq_eq_two_iff hp2).mp sq
    omega
  · rw [h1, neg_one_mul] at sq
    have := (ZMod.exists_sq_eq_neg_two_iff hp2).mp sq
    omega

lemma chain_five_mod_eight_excluded {p n j : ℕ} (hp : p.Prime) (hr : p % 8 = 5)
    (h : p ∣ (fun m : ℕ => orderOf (4 : ZMod m))^[j] n) :
    ¬ ∃ k : ℕ, 0 < k ∧ k ∣ 4 ^ k - 1 ∧ n ∣ k := by
  rintro ⟨k, hk, hd, hn⟩
  exact five_mod_eight_excluded hp hr hk hd ((h.trans (iter_dvd hd hn j)).trans hd)

end Ord29

namespace Ord29

private lemma odd_exp_eq (k : ℕ) :
    2 ^ (2 * k + 1) - 2 = 2 * (4 ^ k - 1) := by
  rw [pow_succ, pow_mul, Nat.mul_sub_left_distrib, mul_one, mul_comm 2 (4 ^ k)]
  norm_num

private lemma odd_self_two {m : ℕ} (ho : Odd m) (hd : m ∣ 2 ^ m - 1) : m = 1 := by
  by_contra hne
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have := Fact.mk hp
  have hpm : p ∣ m := Nat.minFac_dvd m
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast hz)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (he ▸ hpm))
  have he : (2 : ZMod p) ^ m = 1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (hpm.trans hd)
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))] at hz
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hg : Nat.gcd m (p - 1) = 1 := by
    have hp2 := hp.two_le
    have hle := Nat.le_of_dvd (show 0 < p - 1 by omega) (Nat.gcd_dvd_right m (p - 1))
    have hpos := Nat.gcd_pos_of_pos_right m (show 0 < p - 1 by omega)
    by_contra hg
    have hmin : p ≤ Nat.gcd m (p - 1) :=
      Nat.minFac_le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    omega
  have hf : (2 : ZMod p) ^ Nat.gcd m (p - 1) = 1 :=
    pow_gcd_eq_one.mpr ⟨he, ZMod.pow_card_sub_one_eq_one h2⟩
  rw [hg, pow_one] at hf
  exact (one_ne_zero : (1 : ZMod p) ≠ 0) (by linear_combination hf)

theorem ordowski_iff :
    (∀ n : ℕ, 1 < n → n - 1 ∣ 2 ^ n - 2 → Squarefree ((2 ^ n - 2) / (n - 1))) ↔
    (∀ k : ℕ, 0 < k → k ∣ 4 ^ k - 1 → Squarefree ((4 ^ k - 1) / k)) := by
  constructor
  · intro h k hk hd
    have h' := h (2 * k + 1) (by omega)
    rw [odd_exp_eq, Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2),
      Nat.mul_div_mul_left _ _ (by decide : 0 < 2)] at h'
    exact h' hd
  · intro h n hn hd
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ho
    · have he : n = 2 * k + 1 := by omega
      subst n
      rw [odd_exp_eq, Nat.add_sub_cancel, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)] at hd
      rw [odd_exp_eq, Nat.add_sub_cancel, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
      exact h k (by omega) hd
    · have he : 2 ^ n - 2 = 2 * (2 ^ (n - 1) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [he] at hd
      have hm := odd_self_two ho ((Nat.coprime_two_left.mpr ho).symm.dvd_of_dvd_mul_left hd)
      have : n = 2 := by omega
      subst n
      norm_num
      exact Nat.prime_two.squarefree

theorem novak_of_a014945
    (h : ∀ k : ℕ, 0 < k → k ∣ 4 ^ k - 1 → Squarefree ((4 ^ k - 1) / k)) :
    ∀ n : ℕ, n ∣ 2 ^ n + 1 → Squarefree ((2 ^ n + 1) / n) := by
  intro n hd
  have hn := Nat.pos_of_dvd_of_pos hd (by positivity)
  have he : 4 ^ n - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h4, Nat.sub_mul, one_mul, Nat.mul_add, mul_one]
    omega
  have hd' : n ∣ 4 ^ n - 1 := he.symm ▸ dvd_mul_of_dvd_right hd (2 ^ n - 1)
  have hs := h n hn hd'
  rw [he, Nat.mul_div_assoc _ hd] at hs
  exact Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hs

end Ord29

namespace Ord29
namespace Finite

private lemma mpow_cast (p a i n : ℕ) :
    (Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => a ^ x % p)
      (fun _ f x => (f (x / 2) ^ 2 * a ^ (x % 2)) % p) i n : ZMod p) = (a : ZMod p) ^ n := by
  induction i generalizing n with
  | zero => simp [ZMod.natCast_mod]
  | succ i ih =>
    dsimp only
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_pow,
      ← pow_mul, ← pow_add, show n / 2 * 2 + n % 2 = n by omega]

private lemma mem_of_dvd {q : ℕ} (hq : q.Prime) (l : List ℕ)
    (hl : ∀ x ∈ l, Nat.Prime x) (hd : q ∣ l.prod) : q ∈ l := by
  induction l with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons a l ih =>
    rw [List.prod_cons] at hd
    rcases hq.dvd_or_dvd hd with h | h
    · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (hl a (by simp))).mp h))
    · exact List.mem_cons.mpr (.inr (ih (fun x hx => hl x (by simp [hx])) h))

private lemma cert (p a i : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, Nat.Prime x) (he : p - 1 = l.prod)
    (ha : Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => a ^ x % p)
      (fun _ f x => (f (x / 2) ^ 2 * a ^ (x % 2)) % p) i (p - 1) = 1)
    (hb : ∀ q ∈ l, Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => a ^ x % p)
      (fun _ f x => (f (x / 2) ^ 2 * a ^ (x % 2)) % p) i ((p - 1) / q) % p ≠ 1 % p) : p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · rw [← mpow_cast p a i, ha, Nat.cast_one]
  · intro q hq hd h
    rw [← mpow_cast p a i, ← Nat.cast_one (R := ZMod p)] at h
    exact hb q (mem_of_dvd hq l hl (he ▸ hd)) ((ZMod.natCast_eq_natCast_iff _ _ _).mp h)

private lemma sf {a b : ℕ} (h : a.Prime) (hs : Squarefree b) (hc : Nat.Coprime a b) :
    Squarefree (a * b) := (Nat.squarefree_mul hc).mpr ⟨h.squarefree, hs⟩

private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p127 : Nat.Prime 127 := by norm_num
private theorem p163 : Nat.Prime 163 := by norm_num
private theorem p337 : Nat.Prime 337 := by norm_num
private theorem p2593 : Nat.Prime 2593 := by norm_num
private theorem p5419 : Nat.Prime 5419 := by norm_num
private theorem p71119 : Nat.Prime 71119 := by norm_num
private theorem p87211 : Nat.Prime 87211 := by norm_num
private theorem p92737 : Nat.Prime 92737 := by norm_num
private theorem p135433 : Nat.Prime 135433 := by norm_num
private theorem p262657 : Nat.Prime 262657 := by norm_num
private theorem p649657 : Nat.Prime 649657 := by norm_num
private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p602999 : Nat.Prime 602999 := by norm_num
private theorem p97685839 : Nat.Prime 97685839 := by
  apply cert 97685839 6 27 [2, 3, 3, 3, 3, 602999]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact p2 | exact p3 | exact p602999
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p3229 : Nat.Prime 3229 := by norm_num
private theorem p272010961 : Nat.Prime 272010961 := by
  apply cert 272010961 11 29 [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 3229]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact p2 | exact p3 | exact p5 | exact p13 | exact p3229
  · decide +kernel
  · decide +kernel
  · decide +kernel
private theorem p699053 : Nat.Prime 699053 := by norm_num
private theorem p77158673929 : Nat.Prime 77158673929 := by
  apply cert 77158673929 11 37 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact p2 | exact p3 | exact p7 | exact p73 | exact p699053
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem case1 : Squarefree ((4 ^ 1 - 1) / 1 : ℕ) := by
  rw [show (4 ^ 1 - 1) / 1 = 3 by decide +kernel]
  exact p3.squarefree

theorem case3 : Squarefree ((4 ^ 3 - 1) / 3 : ℕ) := by
  rw [show (4 ^ 3 - 1) / 3 = 3 * (7) by decide +kernel]
  exact sf p3 (p7.squarefree) (by decide +kernel)

theorem case9 : Squarefree ((4 ^ 9 - 1) / 9 : ℕ) := by
  rw [show (4 ^ 9 - 1) / 9 = 3 * (7 * (19 * (73))) by decide +kernel]
  exact sf p3 (sf p7 (sf p19 (p73.squarefree) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem case21 : Squarefree ((4 ^ 21 - 1) / 21 : ℕ) := by
  rw [show (4 ^ 21 - 1) / 21 = 3 * (7 * (43 * (127 * (337 * (5419))))) by decide +kernel]
  exact sf p3 (sf p7 (sf p43 (sf p127 (sf p337 (p5419.squarefree) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem case27 : Squarefree ((4 ^ 27 - 1) / 27 : ℕ) := by
  rw [show (4 ^ 27 - 1) / 27 = 3 * (7 * (19 * (73 * (87211 * (262657))))) by decide +kernel]
  exact sf p3 (sf p7 (sf p19 (sf p73 (sf p87211 (p262657.squarefree) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem case63 : Squarefree ((4 ^ 63 - 1) / 63 : ℕ) := by
  rw [show (4 ^ 63 - 1) / 63 = 3 * (7 * (19 * (43 * (73 * (127 * (337 * (5419 * (92737 * (649657 * (77158673929)))))))))) by decide +kernel]
  exact sf p3 (sf p7 (sf p19 (sf p43 (sf p73 (sf p127 (sf p337 (sf p5419 (sf p92737 (sf p649657 (p77158673929.squarefree) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

theorem case81 : Squarefree ((4 ^ 81 - 1) / 81 : ℕ) := by
  rw [show (4 ^ 81 - 1) / 81 = 3 * (7 * (19 * (73 * (163 * (2593 * (71119 * (87211 * (135433 * (262657 * (97685839 * (272010961))))))))))) by decide +kernel]
  exact sf p3 (sf p7 (sf p19 (sf p73 (sf p163 (sf p2593 (sf p71119 (sf p87211 (sf p135433 (sf p262657 (sf p97685839 (p272010961.squarefree) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)

end Finite

theorem squarefree_upto_146 (k : ℕ) (hk : k ≤ 146) (hpos : 0 < k)
    (h : k ∣ 4 ^ k - 1) : Squarefree ((4 ^ k - 1) / k) := by
  have enum : ∀ j : Fin 147, 0 < j.val → j.val ∣ 4 ^ j.val - 1 →
      j.val ∈ [1, 3, 9, 21, 27, 63, 81] := by decide +kernel
  have he : k ∈ [1, 3, 9, 21, 27, 63, 81] := enum ⟨k, by omega⟩ hpos h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finite.case1
  · exact Finite.case3
  · exact Finite.case9
  · exact Finite.case21
  · exact Finite.case27
  · exact Finite.case63
  · exact Finite.case81

end Ord29

namespace OMA.R_oeis_a014945_R1_H2_R1
open Polynomial Ord29

/-- Squarefreeness of the odd-index cyclotomic values at 2 for indices passing the order test. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
  (∀ j ≤ n.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) →
  Squarefree (eval 2 (cyclotomic n ℤ)).natAbs

/-- Squarefreeness of the even-index cyclotomic values at twice those indices. -/
def H2 : Prop := ∀ n : ℕ, 0 < n →
  (∀ j ≤ n.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) →
  Squarefree (eval 2 (cyclotomic (2*n) ℤ)).natAbs

theorem order_two_dvd {p k : ℕ} : orderOf (2 : ZMod p) ∣ 2*k ↔ p ∣ 4^k-1 := by
  rw [orderOf_dvd_iff_pow_eq_one, pow_mul]
  rw [← Ord29.order_iff, orderOf_dvd_iff_pow_eq_one]
  norm_num

theorem main : H1 → H2 → OMA.R_oeis_a014945_R1.H2 := by
  intro h₁ h₂
  apply step_iff_no_reachable.mpr
  rintro p hp hw ⟨k,hk,hkd,hpk⟩
  have hp2 : p ≠ 2 := fun h => OMA.R_oeis_a014945_R1.odd_of_dvd hk hkd (h ▸ hpk)
  let d := orderOf (2 : ZMod p)
  have hdK : d ∣ 2*k := order_two_dvd.mpr (hpk.trans hkd)
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdK (by omega)
  have hsq := (cyclo_sq_iff (d := d) hp hp2 hd).mpr ⟨rfl,hw⟩
  rcases Nat.even_or_odd d with he | ho
  · obtain ⟨n,hn⟩ := he
    have hdn : d = 2*n := by omega
    have hnK : n ∣ k := by rw [hdn] at hdK; exact Nat.dvd_of_mul_dvd_mul_left (by decide) hdK
    have hn0 : 0 < n := by omega
    have hh := h₂ n hn0 ((short_chain_iff hn0).mp ⟨k,hk,hkd,hnK⟩)
    exact (Nat.squarefree_iff_prime_squarefree.mp hh p hp) (by simpa only [← hdn,pow_two] using hsq)
  · have hdK' : d ∣ k := (Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hdK
    have hh := h₁ d hd ((short_chain_iff hd).mp ⟨k,hk,hkd,hdK'⟩)
    exact (Nat.squarefree_iff_prime_squarefree.mp hh p hp) (by simpa only [pow_two] using hsq)

theorem necessary (h : OMA.R_oeis_a014945_R1.H2) : H1 ∧ H2 := by
  have aux (n d : ℕ) (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ 2*n)
      (hc : ∀ j ≤ n.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] n)) :
      Squarefree (eval 2 (cyclotomic d ℤ)).natAbs := by
    obtain ⟨k,hk,hkd,hnk⟩ := (short_chain_iff hn).mpr hc
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hs
    have hs' : p^2 ∣ (eval 2 (cyclotomic d ℤ)).natAbs := by simpa only [pow_two] using hs
    have hpN : p ∣ 2^d-1 :=
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans (hs'.trans (cyclo_dvd_pow_sub_one hd))
    have hp2 : p ≠ 2 := by
      rintro rfl
      have he : 2 ∣ (2:ℕ)^d := dvd_pow_self _ hd.ne'
      have hpos : 0 < (2:ℕ)^d := by positivity
      omega
    obtain ⟨hdp,hw⟩ := (cyclo_sq_iff hp hp2 hd).mp hs'
    have hpk : p ∣ 4^k-1 := order_two_dvd.mp (hdp ▸ hdn.trans (Nat.mul_dvd_mul_left 2 hnk))
    obtain ⟨hp',hg,hpK⟩ := join_divisor hk hkd hpk
    exact step_iff_no_reachable.mp h p hp hw ⟨_,hp',hg,hpK⟩
  exact ⟨fun n hn hc => aux n n hn hn (dvd_mul_left _ _) hc,
    fun n hn hc => aux n (2*n) hn (by omega) (dvd_refl _) hc⟩

end OMA.R_oeis_a014945_R1_H2_R1

namespace Ord29

theorem original_iff_chain :
    (∀ k : ℕ, 0 < k → k ∣ 4^k-1 → Squarefree ((4^k-1)/k)) ↔
      ∀ p : ℕ, p.Prime → p^2 ∣ 2^(p-1)-1 →
        ∃ j ≤ p.log2, Even ((fun m : ℕ => orderOf (4 : ZMod m))^[j] p) := by
  rw [original_iff_step,step_iff_no_reachable]
  constructor
  · intro h p hp hw
    by_contra! bad
    apply h p hp hw
    exact (short_chain_iff hp.pos).mpr (fun j hj => Nat.not_even_iff_odd.mp (bad j hj))
  · rintro h p hp hw hk
    obtain ⟨j,hj,he⟩ := h p hp hw
    exact (Nat.not_even_iff_odd.mpr ((short_chain_iff hp.pos).mp hk j hj)) he

theorem least_counterexample_for_prime {p : ℕ} (hp : p.Prime) (hw : p^2 ∣ 2^(p-1)-1)
    (h : ∀ j ≤ p.log2, Odd ((fun m : ℕ => orderOf (4 : ZMod m))^[j] p)) :
    let K := (Finset.range (p.log2+1)).lcm (fun j => (fun m : ℕ => orderOf (4 : ZMod m))^[j] p)
    0 < K ∧ K ∣ 4^K-1 ∧ p ∣ K ∧ p^2 ∣ (4^K-1)/K ∧
      ∀ k : ℕ, k ∣ 4^k-1 → p ∣ k → K ∣ k := by
  obtain ⟨hK,hg,hpK,hle⟩ := short_chain_lcm hp.pos h
  exact ⟨hK,hg,hpK,(wieferich_sq hK hg hp (hpK.trans hg)).mpr hw,hle⟩

theorem counterexamples_unbounded
    (h : ¬ (∀ k : ℕ, 0 < k → k ∣ 4^k-1 → Squarefree ((4^k-1)/k))) :
    ∃ p : ℕ, p.Prime ∧ ∀ B : ℕ,
      (∃ k : ℕ, B < k ∧ k ∣ 4^k-1 ∧ ¬ p ∣ k ∧ p^2 ∣ (4^k-1)/k) ∧
      (∃ k : ℕ, B < k ∧ k ∣ 4^k-1 ∧ p ∣ k ∧ p^2 ∣ (4^k-1)/k) := by
  rw [original_iff_step,step_iff_no_reachable] at h
  push Not at h
  obtain ⟨p,hp,hw,k,hk,hd,hpK⟩ := h
  have hp5 : 5 ≤ p := by
    by_contra! he
    have table : ∀ q : Fin 5, q.val.Prime → ¬ q.val^2 ∣ 2^(q.val-1)-1 := by decide
    exact table ⟨p,he⟩ hp hw
  obtain ⟨t,ht,hg,hfree,hpN⟩ := prime_free_bridge hp hpK hk hd
  exact ⟨p,hp,unbounded_both hp hp5 ht hg hfree hpN hw⟩

end Ord29
