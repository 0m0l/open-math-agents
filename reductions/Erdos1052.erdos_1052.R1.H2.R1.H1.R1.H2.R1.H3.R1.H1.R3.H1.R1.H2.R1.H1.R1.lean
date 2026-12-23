import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1
import Mathlib

/-!
All 53 residual exponent bases force two distinct simple primes in the
squarefree cofactor (5^p+1)/6 and two distinct new successor primes.
The kernel checks Fermat witnesses, orders of 2 and the exclusion of
Mersenne primes from the core. A separate binary prime yields at least
eight supported primes once the even binary exponent exceeds two.
-/

-- Credit: @kumagi

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H1_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq one_add_pow_dvd_of_odd_mul two_pow_mul_pow_of_odd_primes_eq two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (hK5 mod_of_dvd_odd setup)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1 (core_order_divides no_smooth_of_checks)

private def remainingExponents : List ℕ := [
  907, 937, 991, 1009, 1021, 1039, 1051, 1171, 1213, 1231,
  1279, 1303, 1459, 1489, 1579, 1609, 1657, 1741, 1747, 1759,
  1831, 1861, 1933, 1993, 1999, 2011, 2053, 2113, 2131, 2137,
  2161, 2179, 2239, 2251, 2269, 2281, 2293, 2371, 2377, 2389,
  2473, 2503, 2521, 2539, 2551, 2557, 2617, 2659, 2683, 2719,
  2749, 2797, 2857
]

private def reinforcedExponents : List ℕ := [907, 937, 991, 1009, 1021, 1039, 1051, 1171, 1213, 1231, 1279, 1303, 1459, 1489, 1579, 1609]

/-- The four distinct simple primes forced by the first cofactor. -/
private def coreSupport (p n : ℕ) : Prop :=
  7 ≤ n.primeFactors.card ∧
  ∃ q r s t : ℕ, q ≠ r ∧ s ≠ t ∧ q ∣ (5^p+1)/6 ∧ r ∣ (5^p+1)/6 ∧
    q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1 ∧ s ∣ q+1 ∧ t ∣ r+1 ∧
    ({q,r,s,t} : Finset ℕ).card = 4 ∧
    ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬u^2∣n ∧ u≠2 ∧ u≠3 ∧ u≠5

private def bounded (bases : ℕ → ℕ → Prop) : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5) →
    (∃ p k : ℕ, p.Prime ∧ 859 ≤ p ∧ p % 6 = 1 ∧ 0 < k ∧ p^k = n.factorization 5 ∧ bases n p) →
    Even (padicValNat 2 n) →
    (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
      padicValNat 2 n % 2^(r+1) ≠ 2^r) → padicValNat 2 n ≤ A

private theorem composite_of_fermat {m : ℕ} (hm : 2 < m)
    (w : (2:ZMod m)^(m-1) ≠ 1) : ¬ m.Prime := by
  intro hp
  let _ : Fact m.Prime := ⟨hp⟩
  have nz : (2:ZMod m) ≠ 0 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm)
      ((ZMod.natCast_eq_zero_iff 2 m).mp h)
  exact w (ZMod.pow_card_sub_one_eq_one nz)

/-- The factor-free first layer of the cofactor certificate. -/
private def RootChecks (p : ℕ) : Prop :=
  let c : ℕ := (5^p+1)/6
  2 ≤ c ∧ ¬c.Prime ∧ c%2=1 ∧ c%3=1 ∧ c%5≠0 ∧ c%(p^2)≠1

private theorem many_factors {c : ℕ} (hc : 2 ≤ c) (composite : ¬ c.Prime)
    (free : Squarefree c) : c.primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le hc).mp
  intro power
  obtain ⟨q, k, hq, hk, eq⟩ := (isPrimePow_nat_iff c).mp power
  by_cases h : k = 1
  · exact composite (by simpa [← eq, h] using hq)
  · apply Nat.squarefree_iff_prime_squarefree.mp free q hq
    rw [← eq, ← pow_two]
    exact pow_dvd_pow q (by omega)

private theorem two_forced_primes {p n : ℕ} (hp : p.Prime) (hp7 : 6<p)
    (checks : RootChecks p) (perfect : Erdos1052.IsUnitaryPerfect n)
    (onlyFive : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (oddExp : Odd (n.factorization 5)) (divides : p ∣ n.factorization 5) :
    let c : ℕ := (5^p + 1) / 6
    c ∣ n ∧ Squarefree c ∧ ∃ q r : ℕ, q ≠ r ∧ q.Prime ∧ r.Prime ∧
      q ∣ c ∧ r ∣ c ∧ q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1 := by
  intro c
  obtain ⟨cBig,cComp,cOdd,cThree,cFive,cSpecial⟩ := checks
  have two : ¬ 2 ∣ c := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have three : ¬ 3 ∣ c := fun h => by have := Nat.mod_eq_zero_of_dvd h; omega
  have five : ¬ 5 ∣ c := fun h => cFive (Nat.mod_eq_zero_of_dvd h)
  have pOdd := hp.odd_of_ne_two (by omega)
  have six : 6∣1+(5:ℕ)^p := by simpa only [one_pow] using pOdd.nat_add_dvd_pow_add_pow 1 5
  have fixed : c∣1+(5:ℕ)^p := by
    change ((5:ℕ)^p+1)/6∣1+5^p
    rw [Nat.add_comm (5^p) 1]
    exact Nat.div_dvd_of_dvd six
  have lift : 1 + (5 : ℕ)^p ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd divides (Nat.odd_iff.mp oddExp))
  have seed := fixed.trans lift
  have mem5 : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,
    (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((onlyFive 5).mpr rfl).2.2, perfect.2.ne'⟩
  have cdiv : c ∣ n := by
    have h2n : c ∣ 2 * n := by
      rw [← prod_eq_two_mul perfect]
      exact seed.trans (Finset.dvd_prod_of_mem (fun z : ℕ => 1 + z ^ n.factorization z) mem5)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr two).symm.dvd_of_dvd_mul_left h2n
  have free : Squarefree c := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp sq
    have pc : p ∣ c := (dvd_mul_right p p).trans sq
    have h2 : p ≠ 2 := fun eq => two (eq ▸ pc)
    have h5 : p ≠ 5 := fun eq => five (eq ▸ pc)
    exact h5 ((onlyFive p).mp ⟨hp, h2, by simpa [pow_two] using sq.trans cdiv⟩)
  obtain ⟨hS, _, balance⟩ := setup perfect onlyFive
  obtain ⟨_, _, _, _, _, _, toS, disjoint⟩ := facts hS (hK5 _) balance
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have residue (q : ℕ) (hq : q ∈ c.primeFactors) : q % (6*p) = 1 := by
    obtain ⟨hqP, hc, _⟩ := Nat.mem_primeFactors.mp hq
    have h2 : q ≠ 2 := fun eq => two (eq ▸ hc)
    have h3 : q ≠ 3 := fun eq => three (eq ▸ hc)
    have h5 : q ≠ 5 := fun eq => five (eq ▸ hc)
    have mem := toS q hqP h2 (by simpa using h5) (hc.trans seed)
    have bad := disjoint 3 Nat.prime_three (by decide) (by decide) threes q mem
    have odd := Nat.odd_iff.mp (hqP.odd_of_ne_two h2)
    have mod3 : ¬ 3 ∣ q := fun h => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hqP).mp h).symm
    have qpos := hqP.pos
    have h2d : 2 ∣ q-1 := by omega
    have m3 : q % 3 = 1 := by
      have h0 : q % 3 ≠ 0 := fun h => mod3 (Nat.dvd_of_mod_eq_zero h)
      have h2r : q % 3 ≠ 2 := by
        intro h
        apply bad
        apply Nat.dvd_of_mod_eq_zero
        rw [Nat.add_mod, h]
      have small := Nat.mod_lt q (by decide : 0 < 3)
      omega
    have h3d : 3 ∣ q-1 := by
      use q / 3
      have eq := Nat.mod_add_div q 3
      rw [m3] at eq
      omega
    have hr : 6 ∣ q-1 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2d h3d
    have hpord := core_order_divides hp (by omega) hqP h2 h3 (hc.trans fixed)
    have cop : Nat.Coprime 6 p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp7)).symm
    have hbig : 6*p ∣ q-1 := cop.mul_dvd_of_dvd_of_dvd hr hpord
    have hm := ((Nat.modEq_iff_dvd' (by omega : 1≤q)).mpr hbig).symm
    simpa only [Nat.ModEq,Nat.mod_eq_of_lt (show 1<6*p by omega)] using hm
  have special : ∃ q ∈ c.primeFactors, q % (p^2) ≠ 1 := by
    by_contra! all
    have eq : c ≡ 1 [MOD (p^2)] := by
      rw [← Nat.prod_primeFactors_of_squarefree free]
      exact Nat.ModEq.prod_one (fun q hq => by
        change q % p^2 = 1 % p^2
        rw [Nat.mod_eq_of_lt (show 1<p^2 by nlinarith), all q hq])
    exact cSpecial (by simpa [Nat.ModEq,Nat.mod_eq_of_lt (show 1<p^2 by nlinarith)] using eq)
  obtain ⟨q, hq, special⟩ := special
  have many := many_factors cBig cComp free
  obtain ⟨r, hr, ne⟩ := many.exists_ne q
  exact ⟨cdiv, free, q, r, ne.symm, (Nat.mem_primeFactors.mp hq).1,
    (Nat.mem_primeFactors.mp hr).1, Nat.dvd_of_mem_primeFactors hq,
    Nat.dvd_of_mem_primeFactors hr, residue q hq, residue r hr, special⟩

/-- Two large distinct roots, even if a successor certificate is unavailable. -/
private def rootSupport (p n : ℕ) : Prop :=
  let c := (5^p+1)/6
  c ∣ n ∧ Squarefree c ∧ ∃ q r : ℕ, q ≠ r ∧ q.Prime ∧ r.Prime ∧
    q ∣ c ∧ r ∣ c ∧ q % (6*p) = 1 ∧ r % (6*p) = 1 ∧ q % (p^2) ≠ 1

private theorem order_two_of_list {p u : ℕ} (hu : 0<u)
    (L : List ℕ) (factorization : u=L.prod) (primes : ∀ q∈L, q.Prime)
    (hu1 : (2:ZMod p)^u=1) (proper : ∀ q∈L, (2:ZMod p)^(u/q)≠1) :
    orderOf (2:ZMod p)=u := by
  refine orderOf_eq_of_pow_and_pow_div_prime hu hu1 ?_
  intro q hq hd
  rw [factorization] at hd
  obtain ⟨t,ht,hit⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  exact proper q (((Nat.prime_dvd_prime_iff_eq hq (primes t ht)).mp hit).symm ▸ ht)

private def mersenneChecks (p u : ℕ) : Bool :=
  (List.range (3*p/u)).all (fun j =>
    decide (((5^p+1)/6 : ℕ) % mersenne (u*(j+1)+1) ≠ 0))

private theorem no_mersenne_of_checks {p u : ℕ} (hu : 0<u)
    (checks : mersenneChecks p u = true) :
    ∀ a≤3*p, a.Prime → u∣a-1 → ¬ mersenne a∣((5^p+1)/6 : ℕ) := by
  intro a ha pa ⟨t,ht⟩
  have a2 := pa.two_le
  have e : u*t+1=a := by omega
  have tpos : 0<t := by
    by_contra! h
    have z : t=0 := by omega
    simp [z] at e
    omega
  have tBound : t ≤ 3*p/u :=
    (Nat.le_div_iff_mul_le hu).mpr (by rw [Nat.mul_comm t u]; omega)
  have hit := List.all_eq_true.mp checks (t-1) (List.mem_range.mpr (show t-1 < 3*p/u by omega))
  have nonzero := of_decide_eq_true hit
  rw [Nat.sub_add_cancel tpos,e] at nonzero
  exact fun h => nonzero (Nat.mod_eq_zero_of_dvd h)

/-- A prime from the first cofactor has a successor factor outside 2 and 5. -/
private def AvoidSmooth (p : ℕ) : Prop :=
  ∀ r, r.Prime → r∣(5^p+1)/6 → ∀ a b, r+1≠2^a*5^b

private theorem has_other_prime {p q : ℕ} (checks : AvoidSmooth p) (hp : q.Prime)
    (hq : q ∣ (5^p+1)/6) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 5 ∧ s ∣ q+1 := by
  by_contra! ht
  obtain ⟨a, b, eq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero q) (z := 5)
    (fun u hu h2 hd => by_contra fun h5 => ht u hu h2 h5 hd)
  exact checks q hp hq a b eq

private theorem binary_mod_three {a : ℕ} (evenA : Even a) :
    (2 : ZMod 3)^a+1=2 := by
  calc
    _ = (-1:ZMod 3)^a+1 := by rw [show (2:ZMod 3)=-1 by decide]
    _ = 2 := by rw [evenA.neg_one_pow]; norm_num

/-- At a positive even exponent above two, the binary seed has a
prime factor distinct from 2, 3 and 5. -/
private theorem binary_extra_prime {a : ℕ} (evenA : Even a) (high : 2<a) :
    ∃ v : ℕ, v.Prime ∧ v≠2 ∧ v≠3 ∧ v≠5 ∧ v∣2^a+1 := by
  have noTwo : ¬(2:ℕ) ∣ 2^a+1 := fun h =>
    Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp h)
  have noThree : ¬(3:ℕ) ∣ 2^a+1 := by
    intro h
    have residue := (ZMod.natCast_eq_zero_iff (2^a+1) 3).mpr h
    push_cast at residue
    rw [binary_mod_three evenA] at residue
    exact (by decide : (2:ZMod 3)≠0) residue
  by_contra! missing
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=5) (Nat.succ_ne_zero (2^a))
    (fun {v} prime hit => by
      by_contra apart
      exact missing v prime (fun e => noTwo (e ▸ hit)) (fun e => noThree (e ▸ hit)) apart hit)
  let j := (2^a+1 : ℕ).primeFactorsList.length
  change 2^a+1 = 5^j at pure
  rcases Nat.even_or_odd j with evenJ | ⟨k,hk⟩
  · have residue := congrArg (fun z : ℕ => (z:ZMod 3)) pure
    push_cast at residue
    rw [binary_mod_three evenA,show (5:ZMod 3)=-1 by decide,evenJ.neg_one_pow] at residue
    exact (by decide : (2:ZMod 3)≠1) residue
  · have hd : (8:ℕ)∣2^a := by
      rw [← show (2:ℕ)^3=8 by decide]
      exact pow_dvd_pow (2:ℕ) (show 3≤a by omega)
    have zero := (ZMod.natCast_eq_zero_iff (2^a) 8).mpr hd
    push_cast at zero
    have residue := congrArg (fun z : ℕ => (z:ZMod 8)) pure
    push_cast at residue
    rw [zero,zero_add,hk,pow_succ,pow_mul,show (5:ZMod 8)^2=1 by decide,
      one_pow,one_mul] at residue
    exact (by decide : (1:ZMod 8)≠5) residue

/-- The two cofactor primes have different odd successor factors outside 3 and 5.
All four are simple in n. In particular n has at least seven distinct prime divisors. -/
private theorem four_simple {p n : ℕ} (hp : p.Prime) (hp7 : 6<p)
    (roots : rootSupport p n) (avoid : AvoidSmooth p)
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ho : Odd (n.factorization 5)) (hd : p ∣ n.factorization 5) : coreSupport p n ∧
    (Even (padicValNat 2 n) → 2 < padicValNat 2 n → 8 ≤ n.primeFactors.card) := by
  obtain ⟨_, _, q, r, qr, qp, rp, qc, rc, qm, rm, special⟩ := roots
  obtain ⟨s, sp, s2, s5, sq⟩ := has_other_prime avoid qp qc
  obtain ⟨t, tp, t2, t5, tr⟩ := has_other_prime avoid rp rc
  let S := (n.primeFactors.erase 2).filter (fun z => ¬ z ∈ ({5} : Finset ℕ))
  obtain ⟨hS, _, balance⟩ := setup hn hs
  obtain ⟨child, binary, exclusive, binarySeparate, _, _, feed, separate⟩ := facts hS (hK5 _) balance
  have lift : 1 + (5:ℕ)^p ∣ 1 + 5^(n.factorization 5) :=
    one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd (Nat.odd_iff.mp ho))
  have six : 6∣1+(5:ℕ)^p := by
    simpa only [one_pow] using (hp.odd_of_ne_two (by omega)).nat_add_dvd_pow_add_pow 1 5
  have fixed : (5^p+1)/6 ∣ 1+(5:ℕ)^p := by
    rw [Nat.add_comm (5^p) 1]
    exact Nat.div_dvd_of_dvd six
  have seed := fixed.trans lift
  have above {u : ℕ} (up : u.Prime) (mod : u%(6*p)=1) : 5<u := by
    by_contra! small
    have e := Nat.mod_eq_of_lt (show u<6*p by omega)
    have u2 := up.two_le
    omega
  have qbig := above qp qm
  have rbig := above rp rm
  have q2 : q ≠ 2 := by omega
  have r2 : r ≠ 2 := by omega
  have q5 : q ≠ 5 := by omega
  have r5 : r ≠ 5 := by omega
  have q3 : q ≠ 3 := by omega
  have r3 : r ≠ 3 := by omega
  have qS : q ∈ S := feed q qp q2 (by simpa using q5) (qc.trans seed)
  have rS : r ∈ S := feed r rp r2 (by simpa using r5) (rc.trans seed)
  have sS : s ∈ S := child s sp s2 (by simpa using s5) q qS sq
  have tS : t ∈ S := child t tp t2 (by simpa using t5) r rS tr
  have threes : 3 ∣ 1 + 5 ^ (n.factorization 5) := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (1 : ℕ) 5)
  have threeS : 3 ∈ S := feed 3 Nat.prime_three (by decide) (by decide) threes
  have s3 : s ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes q qS (h ▸ sq)
  have t3 : t ≠ 3 := fun h => separate 3 Nat.prime_three (by decide) (by decide) threes r rS (h ▸ tr)
  have st : s ≠ t := fun h => qr (exclusive s sp s2 (by simpa using s5) q qS r rS sq (h ▸ tr))
  have qs : q ≠ s := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) q qS (h ▸ sq)
  have qt : q ≠ t := fun h => separate q qp q2 (by simpa using q5) (qc.trans seed) r rS (h ▸ tr)
  have rs : r ≠ s := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) q qS (h ▸ sq)
  have rt : r ≠ t := fun h => separate r rp r2 (by simpa using r5) (rc.trans seed) r rS (h ▸ tr)
  have member {u : ℕ} (uS : u ∈ S) : u ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp uS).1).2
  have four : ({q,r,s,t} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, qr, qs, qt, rs, rt, st]
  have simple {u : ℕ} (uS : u ∈ S) (u3 : u ≠ 3) :
      u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    obtain ⟨prime, divisor, _⟩ := Nat.mem_primeFactors.mp (member uS)
    have u2 := (hS u uS).2
    have u5 : u ≠ 5 := by simpa using (Finset.mem_filter.mp uS).2
    exact ⟨prime, divisor, fun h => u5 ((hs u).mp ⟨prime,u2,h⟩), u2, u3, u5⟩
  have all : ∀ u ∈ ({q,r,s,t} : Finset ℕ), u.Prime ∧ u ∣ n ∧ ¬ u^2 ∣ n ∧ u ≠ 2 ∧ u ≠ 3 ∧ u ≠ 5 := by
    intro u mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h | h
    · exact h ▸ simple qS q3
    · exact h ▸ simple rS r3
    · exact h ▸ simple sS s3
    · exact h ▸ simple tS t3
  have five_n : 5 ∣ n := (dvd_pow_self 5 (by decide : 2 ≠ 0)).trans ((hs 5).mpr rfl).2.2
  have small : ({2,3,5} : Finset ℕ) ⊆ n.primeFactors := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩)
        (And.intro (member threeS) (Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), five_n, hn.2.ne'⟩))
  have subset : ({q,r,s,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro u mem
    exact Nat.mem_primeFactors.mpr ⟨(all u mem).1, (all u mem).2.1, hn.2.ne'⟩
  have dis : Disjoint ({q,r,s,t} : Finset ℕ) {2,3,5} := by
    apply Finset.disjoint_left.mpr
    intro u mem
    obtain ⟨_, _, _, u2, u3, u5⟩ := all u mem
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro u2 (And.intro u3 u5)
  have lower := Finset.card_le_card (Finset.union_subset subset small)
  rw [Finset.card_union_of_disjoint dis, four, show ({2,3,5} : Finset ℕ).card = 3 by decide] at lower
  refine ⟨⟨lower,q,r,s,t,qr,st,qc,rc,qm,rm,special,sq,tr,four,all⟩,?_⟩
  intro evenA high
  obtain ⟨v,vp,v2,v3,v5,vBinary⟩ := binary_extra_prime evenA high
  have vS : v∈S := binary v vp v2 (by simpa using v5) vBinary
  have notCore : ¬v∣1+5^n.factorization 5 := by
    intro hv
    exact S_sq hS (hK5 _) balance vp v2 (by simpa using v5)
      ((mul_dvd_mul vBinary hv).mul_right _)
  have vq : v≠q := fun eq => notCore (eq.symm ▸ qc.trans seed)
  have vr : v≠r := fun eq => notCore (eq.symm ▸ rc.trans seed)
  have vs : v≠s := fun eq =>
    binarySeparate v vp v2 (by simpa using v5) vBinary q qS (eq.symm ▸ sq)
  have vt : v≠t := fun eq =>
    binarySeparate v vp v2 (by simpa using v5) vBinary r rS (eq.symm ▸ tr)
  have new : v∉({q,r,s,t} : Finset ℕ) ∪ {2,3,5} := by simp [vq,vr,vs,vt,v2,v3,v5]
  have full := Finset.card_le_card (Finset.insert_subset_iff.mpr
    ⟨member vS,Finset.union_subset subset small⟩ :
    insert v (({q,r,s,t} : Finset ℕ) ∪ {2,3,5}) ⊆ n.primeFactors)
  rw [Finset.card_insert_of_notMem new,Finset.card_union_of_disjoint dis,
    four,show ({2,3,5} : Finset ℕ).card=3 by decide] at full
  exact full



set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_907_checks : RootChecks 907 := by
  unfold RootChecks
  intro c
  have eq : c = 1540432534071321238245770309268263713088778885292672105993701434432562276865780209919601503112836079817599026834055977540727160681227623703267258828710164153332308685361103508006594307502698458680426487198176381987338218673975933525485191906523962521531075331510428670320233178087767525197307021983591443229218167345810291046088322069361974409755057522056620126183748112478983593543261258886897493247811907748152325245072417224654668434602199051309388587863497296877309211259960582794460766745788322590623404005324130743822799984938328317193670269792767012893501192571508424163088435528363145972143473845979618393660833438237508138021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_937_checks : RootChecks 937 := by
  unfold RootChecks
  intro c
  have eq : c = 1434639593652748724674592082638539106667767172020554641255830819190072153569925771951304285892132744023202943461067953650585525372277594826433117341911573105801184368656113285577478173657039607577423087505787966761121730016522047599298126908507163190777483704975274084434130394913039659333701265960551279810460440205233442640014292736874869474913047181495111553169552341549642005509940217143760522126976314697556500551358253904296707766691408167881321709475943163854357983227782494197097389722045811443238895391415926389231160269061409232387012122005938564328012235994924254867330599136988768328114854028429480636176498083618942776714296390612920125325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_991_checks : RootChecks 991 := by
  unfold RootChecks
  intro c
  have eq : c = 79638495445608011007154307816432398473991803423719084767719623662589176403266187473445574579019187401352105807387668703933054935155544097693143109734735424532003043510470412823380913150796956288947241881281289652756523734595919683482041879136035422191846261662244393055528090814179068520278840568357785468259792971703250477056540020774625913963676148238097305019331370121140723256633065904250863405287947632691186758488913416636862261748864187265246711826313273033492888998573638559114040143096836046512293238531561633776820767153326554165627244708299734794910275992026141559783669562177442120993456577317497515410088420241215988277477610435990403055268640105287166382671178629000981648763021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1009_checks : RootChecks 1009 := by
  unfold RootChecks
  intro c
  have eq : c = 303796750814849895504586440339784234901396955199123705931547636652332978833260297673971460643841504674347327451277422729236812344190765753529140891016904543045055555383569384854816105464160752445019691014409216509843916834243468030861060635131971062438378378533341953489410746819225572663417207978659765122450992476284982593752060015772346168379501908256901950909924965366900342012913001648906186696197310000195261987643865267322014853473145245610224578194859592565509372705740503536659393856417984186219380334974524054629595821965509621298321703751753749065056899993996206511625936745366829380010439214010229169502595597233642533407125894302331554623674927159451165705380167499545981020977099736531575521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1021_checks : RootChecks 1021 := by
  unfold RootChecks
  intro c
  have eq : c = 74169128616906712769674423911080135473973866015411061018444247229573481160463939861809438633750367352135577991034527033505081138718448670295200412845923960704359266451066744349320338248086121202397385501564750124473612508360221687221938631624016372665619721321616687863625670610162493326029591791664981719348386835030513328552749027288170451264526833070532702858868399747778403811746338293189986986376296386766421383702115543779788782586217100979058734910854392716188811695737427621254734828227046920463715902093389661774803667472048247387285572205018005142836157225096730105377425963224323579104111136232966105835594628230869759132599095288655164703045636513537882252290079955943843022699487240364154179890950521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1039_checks : RootChecks 1039 := by
  unfold RootChecks
  intro c
  have eq : c = 282932772128702975348184295315094510932822670041698688577439297598165440217834243247258905920983762177030860866678341039676975779413027459317018176444717257325589242748515107533723214142174229440297643667468071458715868028107535122764353300567689409887770543371645690397741968575143788627737395445499350430863902416345647157870288952973062329347712833673601924357865904799569716689095833943138072915558991953912435087974989104384570246071689990917429866450707980026965376646947584614771785080822169954161513908742483756159987134826844205426351822681495686122269276523959083959111884930512708965698666138584007666914347184108237301378628140596981676876242204717780617722664184402251598444745968781906716079295923312505086263021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1051_checks : RootChecks 1051 := by
  unfold RootChecks
  intro c
  have eq : c = 69075383820484124840865306473411745833208659678149093890976391015177109428182188292787818828365176312751675016278891855389886664895758657059818890733573549151755186217899196175225394077679255234447666911002947133475553717799691192081140942521408547335881480315343186132261222796665964020443700059936364851285132425865636513151926013909439045250906453533594219813932105663957450363548787583773943582900144519998153097650143824312639220232346189188825650988942377936270843907946187650090767841997600086465213356626582948281246859088585011090417925459349532744694647588857198232205050031863454337328775912740236246805260542995175122406891635887934979706113819511176908623697310645080956651549308784645194355296856277467062075932820638021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1171_checks : RootChecks 1171 := by
  unfold RootChecks
  intro c
  have eq : c = 51966543015590610072871482591065064507500185288059745013660954197144674298354062598192847070569830909582900449024858911307656875677816533975807614303530635095458386926847957596447729036808747971186076536624804539544975454145713010315687262712603957881933209236563760626472418643381896767021518753882100911754264494419243162409575540310738168703491816946902692187217927474996132692959107838756161989449387769823273997077377722275770121148585623005852299978264476758608444420759072105865129677966191858157532567863201996386449385275140518974210299161303762388591505581246604178335620889320638805493112720713327517303972476442843557591164724212149308407430055184206285778395256390609791187768438960193370935518259357462588453270136170831123865609503526492752739234117422639878444730101210898472648599029829104741414388021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1213_checks : RootChecks 1213 := by
  unfold RootChecks
  intro c
  have eq : c = 11815823885533657192552591957579594351841520912798783914163540020386943592337516428913851784857304416978627261647684215701623742388123112954373849402948197870377586452115783139663046548959925524101453569670594456407565179266774296210243679232145031592593388549304054464863024496340107536302984670756382209163863193320876953841792678829446724353941094010884328824253754527261692758874939463284172686473854757837960732348933043403069432576691184068716279393416806842335164315217996796915288013671259218007783731050767982284571504641267101527366844302674454044925256671660145952577209047676805950116684635011853860602053027024076881750980811423721504162911072668113385083960396602972148500104694667287133355675509700964218712504165562411600118505135361941200412555671715072066591512816833278173509961341057784179932784359342197907002021869023640950521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1231_checks : RootChecks 1231 := by
  unfold RootChecks
  intro c
  have eq : c = 45073791067251805086336486654585244567266544009394775063184890824840330476141038623481185092381684940256604239073502409750456780960552646462912938701432029229650827225173122938778101154174520584493459967310312104826222149912926850167250363281803251619695238301483362063839052186356001038753451045060662113814785741122730079047365870778834245124592186015641513154044168576285143886089094021927538629432124167777865342517597364055898409182324157976975553105990626687374741803047167956982757620511090156584868358805725030077253359379833608731715562067697349719716097532883247194584690275866721916643847026870170061500751598450000311855242963499914185191768923447087803207246385967148393631380823773525746748640097431046366548554098367353821252842465827717591905806242809570566526461856206047719993443836432587356310975491875449779518210865110935022433598836263021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1279_checks : RootChecks 1279 := by
  unfold RootChecks
  intro c
  have eq : c = 160134274080021317439333780379887331574432153080759544619073476300884559279826073291563606532796217650572871488185109035919342023250609395514178383384631946845114311007212119402176501929256320211768595979543448865549571813150915212159654157921562684022714642756154155960640580454267482362075195983168861295861467443738242192265509341022899452598665654135038185593643932862609147655380660147015485355240557537747269174550969822433538102694413957667675962802855688548841121854050470421465340182404766823455831423948314658209047534071464755568980685281478847484905605586232181261808770059455475790755397109670959073571167147242989556784362163099594714281326884897850260384353710091248478986546017827399690065135819704687373205424088835094029735879195995514094995137962518933841687604968505978746383689200288058019022853855075005141082339097774447447028474429455332147161546648324777682622273763021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1303_checks : RootChecks 1303 := by
  unfold RootChecks
  intro c
  have eq : c = 9544746522904713001211510919325788710977563445613357104007808941655430750836495953295445831584704974327854602824754061455687405064738356799732350312747475316829342306090123617778807993486900342212235687943902544113968122789318276176432022924516360999507584736117968318500553396598546645765018223712972479811994281037941109673113187612467971599022487052383314704516168407357284286938945063770740351393256040677265475663600553419204837244416115144948718714884262594511575809362558747617324601555154730287541831967134157312455626372782275412617962675182750671202278470172416046965644959178893315241062468866763059709737726881682250308058390802120847361166887575259820245763880615904836594256521333897095326491345149558029961909299423402191980831575154990797936626551301415791612124739200233146332722258584979654492309919302165814702650254832175221862105991211851367185208001632975201763050184429933627446492513021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1459_checks : RootChecks 1459 := by
  unfold RootChecks
  intro c
  have eq : c = 104492489413406341837795952225199465145975489108227715124393405193432636053617396362672164378710580797632624088847200152359036991434399833105236903215464957631993053089473495133562775844054013484461925876952107450991580638347298671072741642404529483999763955382542122705608476126606813804529912374723714059307902128979395533019947323622891800805647263104960822951273717240263789136518146679892042242384100901067752759449876339642550215458463753556846060508586428038063346618775619224472152769644649272824271374330890686814756568028799722070376813271105362672617491950617232279451419476302367247970742843004833888998212524528541593552478600897450346391518274561030384436967430278923499390771797817498847317597215682690961354334174156426248736576128615363329433097820691123471317328183345152255454019020464434554348279394479987730762106741587243089033539342906794217672352894422813916348680376230213914351504240135581847221620958670571504864514576591638657571765164719634004086343288577228468246479072452833255132039388021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1489_checks : RootChecks 1489 := by
  unfold RootChecks
  intro c
  have eq : c = 97316214268474226666424378962441780740372360784772518206754145392619665762053240428373370672306586799800977193608135126865503370235115134255249894424774644553654876620949707118387125287255284827632760514460604126557317225585969789952730426941560100763816344908012191490836884944333521467195742181244971285860894368010941457953254993653755449508919625640810302413323630802579027727728846184808800222709868942450501732015867102558305687698036202748162728276649888640328633243940416001223169983965018086903049959177980839102302275624870995125152928075851279005983371241593018434430863220526247516247204358693988890385453146443275356248466857613483766458479943276411280442930227405320386766243537717963426669684439602020160625068633031497009784519792176190139197835531729388489683464340255737542597594690010356301766149135753500955889100899535457686552348866040626743503243564090518202957399539863889957174197062976268909146656243755083070010426059916278959784438055678861219516343705893706966421081752006740546908266272415251781543095906575521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1579_checks : RootChecks 1579 := by
  unfold RootChecks
  intro c
  have eq : c = 78611411845642776195646236071333347798075761453468874954239671294489649029744379836984983603528529547665860884480886311974539428973216240649229242010243677417742626815658037947281163720569881617106286213551334559475428792279300899962124653160635645844662933725798693235176334879224932917574695486643544729430624863511741016524679349110869070715786628857618276753602476197190099131446052250445503970984259173474926589075643004444812635633467834898868475925987498662851376002666850916329234475156818009264129768353528208767452570886529319045156902662032177562984678571825870712832204719914752954730351033446331660148138928383342796701508879969279513277928570870856048400468358295461850082204916950743982091500188828268938917093625098894461723609222069950046247311414484535124890376172667881345027536377671689968409911706813935468055077545921419356648620555550929348051256405084116551047936125468197260454755026215354568297579454889242659459653539529438411349501429885939859266228268569398149757061552340382445711612395812492143394236578931056337278486037066906594346129185287471348904849340518315633138021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1609_checks : RootChecks 1609 := by
  unfold RootChecks
  intro c
  have eq : c = 73212582474241756084976937688266251048143730921176145741939238546872184639558549818568847704239682804481928129196992434537540589434296116837513858461979476192726406097093632395641099401349091545777661924763894229638789586982970032805693012811835525412729879585838590967633142023556803276366270600486122751078219025872406565141565491548617436285863284820335243599119108353918510611584458733392417403854671095940216061729605313804757441983993942755151983281585852301541134717563959691980140726228075110599519469173185721754517937904716766481433904415026472474434113662527753704071235582153082783082827025508816968787590906380994987396065965266227268872716064444609031454164868495857203455832709512434883128386166718107591305946582089079973961794024398503868139638951499513466740377408143022418979123586483010992789558793244823318026100793780218210675400267868236962753586848344762391455412027862106692469450669563705630877594887175823244694297704407422255118844499705303329291034739994814758894091055114178402080770950589787348540720137703284935353776474545622798005239279277130355038539823627393351065014333774646123250325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1657_checks : RootChecks 1657 := by
  unfold RootChecks
  intro c
  have eq : c = 260103343216548509832992897686190229393843263925049831690967176267549322117952747456715370703647077748435123571358191563751704895801339449823479762578342459962948418084826700165170263550426069605868171396295076041975809697898718414441862779582363619868807374707268532772392937685725667323191141379674188098214738665605262344874281735757710394401923127888434960649700785331782919526178185994753339840651559796712234848320141060912495738875783298578710341365599320445558130350477056296583600407601278130441071813454761218603003449007064654386432438624248932777171154606775451526599012134088734111553360952160634300822973253207930310523700133509192045525239451978226524368284588092085142306447343374155718466007295994684480809932061934404053580017632890899890226559959314703955401090980156988120267853000495289680278996489607917361390224164737426131478771182046603494887857438103972610063195346662136460016692288248327823217191533358854530512963181392017926607865162599265322608611725722535222239496928559455575967159825942287016220860130400484903225960218782201131678417309264014374429549376186064616920441259305527109014823568718573672716350605090459187825521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1741_checks : RootChecks 1741 := by
  unfold RootChecks
  intro c
  have eq : c = 13447027673059687001041931107261224399118028514085157350165972412709875434077881284655334215163117069505473940735984542974096956307517144146201943798761850257801925578365644797953695074925035806004213786812494246989592170415548831322559559161898423579188096827397644143757335494999455450545778898361133744970891071602029768282538617782894598541474268993973628027016555703257485320165501463839675078171160280134063888676864495986406842512320800224531179156118834555652348795083664050922180086424545833552239092867474193723425445977355801978015758137807590241996050696333552392209284949134820607577688144814248492072184282516408665874743428489040778686866186067730040143763484560537622862024129168055355730045446305132739925058290843262597567689870517213100264704822932672275276400044405598553822083085696365767462069092445026554820547343337210443825606060281114025220040886177494578050417671187563886419647662487911107909605968875381683201970510052695611367457977723342840841588161329210804926871710327886474228004554999380530545076883264237229750347277756649026645531571988764394549700766650760619844346581756286540787028484710801616890340944014401890801200240852693014947522754988969613994716686041404803593953450521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1747_checks : RootChecks 1747 := by
  unfold RootChecks
  intro c
  have eq : c = 210109807391557609391280173550956631236219195532580583596343318948591803657466895072739597111923704211023030323999758483970264942304955377284405371855653910278155087161963199968026485545703684468815840418945222609212377662742950489414993111904662868424814012928088189746208367109366491414777795286892714765170172993781715129414665902857728102210535453030837937922133682863398208127585960372494923096424379377094748260576007749787606914255012503508299674314356789932067949923182250795659063850383528649253735826054284276928522593396184405906496220903243597531188292130211756128270077330231571993401377262722632688627879414318885404292866070141262166982284157308281877246304446258400357219127018250864933281960098517699061329035794425978086995154226831454691636012858323004301193750693837477403470048214005715116594829569453539919071052239643913184775094691892406644063138846523352782037776112305685725306994726373611061087593263677838800030789219573368927616530901927231888149815020768918826982370473873226159812571171865320789766826301003706714849176214947641041336430812324443664839074478918134685067915339941977199797320073606275263911577250225029543768753763323328358555043046702650218667448219396950056155522664388021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1759_checks : RootChecks 1759 := by
  unfold RootChecks
  intro c
  have eq : c = 51296339695204494480293011120839021297905077034321431542076005602683545814811253679868065701153248098394294512695253536125552964429920746407325530238196755439002706826651171867193966197681563591019492289781548488577240640318103146829832302711099333111526858625021530699757902126310178568060985177464041690715374266059989045267252417689875024953744007087606918438020918667821828156148916106566143334087983246361022524554689392037989969300540161989330975174403513167008776836714416698158951135347541174134212848157784247297002586278365333473265678931455956428512766633352479523503436848201067381201508120781892746247040872636446631907438005405581583735909218092842255187086046449804774711700932190152571602041039677172622394784129498529806395301324910023118075198451739014721971130540487665381706554739747489042137409562854868144304456113194314742376732102512794590835727257451990425302191433668380304030028009368557387960838199140097363288766899309904523343879614728328097692825932804911822993742791472955605422991008756181833439166577393483084679974661852451426107527053790147379111102167704622725846659018540521777294267596095282046853412414605720103459168399248859462537852306323889213541857475438708509803594400485356648763021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1831_checks : RootChecks 1831 := by
  unfold RootChecks
  intro c
  have eq : c = 10862422448846705326185544114384736225138430082616855475490967070566433870900663440810015000267793268686308607067188298399243953645916891296046221808074961784557647804161359183921328669153146753441985974614505569444064615304784260607555100426842459324555808007107570188183224396167959133429487989781255530793043782172154290876966550589601636475024832081588673315406023660505987790234056256212535234425956040153160761851814266863908929994894561597906536633046483640218208552818430905755541885794782353049474850549785003668433445330445318449411488651522817371784345822452646533058515846699303427595793700459354452554395153862302583838902716302225794719484290106303721504068283365754932929136672077249290282556114502240526019677039241139590847946372441768230636516048669307387466159213917261976735993204249093865954091479294651549847190810799422596268923106037558019412078117036401418988519922211592400529742375738262313883691999196899815484869752828273186378000655809746381546914193286234424514950215774147141653221971958130213772069524034258872925617338032357486875296447810467642661795921855840379719431397280053597348703931502839867334334915294040096520033033902831870223418393228356220087868790504765201234093633682500977860008690241787361376498329453473464430620272954305013021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1861_checks : RootChecks 1861 := by
  unfold RootChecks
  intro c
  have eq : c = 10116419241620884580710478233531803102361438872867129254612109689569504811335972920814543031405464996291611908997584412246238397104588236004157198414276318423969343122245147064254925278158063770683469227156141371879786826022699717998090293655956591781746417290631281387231521677382252303352102627774007181444246119048590111431634566364438865776196897105862082275940127354586485577965207636554292621487710662328787857528602952942167343567027302084403612309178787879849046983587025576974769947859255925798299583187126557965235268073571211145642668615582228984482908456076538686695057755987442496787564550022924740383769528812079302816561159027950647025820138031899669677082713102693607033357650113524208108481126373857749644366129526067144095847730004944122057888702181454177448674304333759450107806552433496216269295177696879533908507610484419945877905102481653931934459243934975395899750219855077937738729990775009909536402671781275249537890546795235189029947534026341868142517463570679001989728040782871788044666845312463318716799397053438120452330762550567730213791549029264266287717895448059197253949378877928105507701571567766244834600868908725768812031516714796303048188233029429074458655706145581976728601040022914277259268509449239225477444314820201568706538782412470330503613998492558797200521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1933_checks : RootChecks 1933 := by
  unfold RootChecks
  intro c
  have eq : c = 2142235101472562941611887162698382696182867904120362688242377127868141117161194653352744962628646842152949787106795497944369731514832925269120647067322441451104201452352080593363140550240878346031670303907321866523125690275713440182002369592885787372900230619882720464073446871662186956036873159745719384678101999060172151689278054711143980310624462626364426033131892509784062824487314864593758215740875338224768183727767731628620979337579931687856900237293229184138534968776056462020506869754051104819950263905476367707936327152155373570230490565324240236047524468362544122426736358797791113480338006407090708405456726797757214859895936415718160414736505010776953458279567432665050495517050424584063889258756305260257782390148100751409806640390618771774841341508653479076734732012150707672987357170048789767650213808514519089503991747283041488470170803622982838902872401418240073003331158679832712680335254444275548762521504033871924260061837191355659369491662673973151949353458727669504580705089419979086595099703203978684409430207829594332574454670806691873388034237299141633299086569257990212088325799007926224223650506908071707776726534112297376965540903282672887687309165879882189048161647523630117517838654112413270303155993345072391385325286819897560456125665891250887155815371644675788353493802048805484441092635468824785978843768437703450521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1993_checks : RootChecks 1993 := by
  unfold RootChecks
  intro c
  have eq : c = 1858092760793006224122921705552826089783275465110482904883945222292968288726670381607410933503954747960653671931190425735723584506024178416017662042564914530368322270359530094602177946323180677087585826931620767400667954580729818328187875891501802822023742458349832421046632778256583806046683577996407065491010420516814753430221962830028153554535032462132990536556643749475980033770377828310353514104712300256783290050364754558542990223162584974157200202055468030280216900469774222674513843850788081413878564869427881003166875370637296074052902954587066158178708098378792529954281787308605697235945961038372082831674556369913968844380325689846570140787312452512186499476900599391949397557128480736099344609483633977227592928630710247305159385839047242959914727548781965858702990717624392990627161014294951308896941031159020284085896027109625808634653032858591695678361980901272040338337263286193964152994603827407119024073184372872137113589586016878084520537585637757788071180875134604582547743602104882333805792752477024473373021062746335921116217173096583110774473177484405362908005823455509345703001201049955740301741167776951059954013262015806524367987718415293977864644376744760423607467955262424507479680989036422275511407220306245642060566792084280695170171089888921662314747739294554751022977604314056248834945008163743023261695535110988664850185705009385136084650487949450810750325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_1999_checks : RootChecks 1999 := by
  unfold RootChecks
  intro c
  have eq : c = 29032699387390722251920651649262907652863679142351295388811644098327629511354224712615795835999292936885213623924850402120681007906627787750275969415076789537005035474367657728159030411299698079493528545806574490635436790323903411377935560804715669094120975911716131578853637160259121969479430906193860398297037820575230522347218169219189899289609882220827977133697558585562188027662153567349273657886129691512238907036949289977234222236915390221206253157116687973128389069840222229289278810168563772091852576084810640674482427666207751157076608665422908721542314037168633280535652926696964019311655641224563794244914943279905763193442588903852658449801757070502914054326571865499209336830132511501552259523181780894181139509854847614143115403735113171248667617949718216542234229962881140478549390848358614201514703611859691938842125423587903259916453638415495244974405951582375630286519738846780689890540684803236234751143505826127142399837281513720070633399775589965438612201173978196602308493782888786465715511757453507396453454105411498767440893329634111105851143398193833795437590991492333526609393766405558442214705746514860311781457218996976943249808100238968404135068386636881618866686800975382929370015453694098054865737817285088157196356126316885862033923279514400973667933426477417984734025067407128888046015752558484738463992736109197888284151640771642751322663874210168917973836263021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2011_checks : RootChecks 2011 := by
  unfold RootChecks
  intro c
  have eq : c = 7088061373874688049785315344058327063687421665613109225784092797443268923670465017728465780273264877169241607403527930205244386695954049743719719095477731820557869988859291437538825784008715351438849742628558225252792185137671731293441299024588786399931878884696321186243563759828887199579939186082485448802987749163874639244926310844528784006252412651569330354906630514053268561440955460778631264132355881716855201913317697748348198788309421440724182899686691399689548112753960505197577834513809514670862445333205722820918561441945251747333156412456764824595291512980623359505774640306875981277259678033340770079324937324195742967149069556604652941846132097290750501544573209350392904499544070190808657110151801976118442263148156155796659034115017864074381742663505423960506403799531528437145847375087552295291675686489182602256378277243140444315540439066283018792579578023040925362919858116889816867807784375790096374790894977081821874960273807060564119482367087393905911181927240770654860472114963082633231326112659547704212269068703979191269749348055202906701939306199666453964255613157307989894871525001357041556324645145229568306019828856683824035597680722404395540788180331269926481124707269380597990726429124535657926205521798117225878016632401583462410625800662695550211897809198588375179205338722443576183109314589473813101560726589159640694372959172764343584634734914592020989706118901570638021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2053_checks : RootChecks 2053 := by
  unfold RootChecks
  intro c
  have eq : c = 1611638566345092851812595505193332215569039741606754711434426280321365294110015615326225492998051976694396582252813443620935774264570238698006441858405590169367740142856585279682536971451717215913697542107128862256284306826653785559174434416624714322081644896728976433733706417076265824921378949985065775945938127998459694764489156760766669323459703412383835337756552351960014803226148492462614573044528670315425006700324433438333516912350528728148716004326773008799488732791806002114203200679596537763896423105781132749352437131607360185474398443251803843076070623506125993914287082658774120608827542590311343264903584286957025816979937543829840465570244327248190188935171411083136468846429140783313563840727465953049987152359825849043013257440865769257102725228720697478026159796975554954120945552651290266860923040096436716852708349789086342824598532176033363337542045433802042080724244923860582472982010671282772904030683770788942155140892693239166901431046218793632285992754814462990648387884667291162539032964709701378572451419291605632513380748617965515837099543705259396566419948875888619544382783033451469590619273082036117627017081044114962432012744266649950882490015904129433347662758767314835038343160050439032130772266509238130738143952931200934110762728019539179106663552647339287245632781087452616744283048908408503189448476084444255478586673955934280362415560128873044275157126071819820486060355809361984332402547200521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2113_checks : RootChecks 2113 := by
  unfold RootChecks
  intro c
  have eq : c = 1397873627914218753163877726955245154775511527012496058373242670548404915668527447840234397174716936876334527500865271086700840235334529751762314366691350242331622884658045846419918155574995205428585848007821316893697488290907748851427146883339489651516857144441533343631143424913113233154312925105947226731300150891264695890156170809236436013370689413953664012726714777033755826596759807829892391585244774891900506035989319579491208065140484616402299232063345849757630215408175588133989076279267477351857618729659715706627566854734212747792680735282013495982744915717877956790645458759100618590539030937281702510983555614238112351794347760899420567123067483297936358772165138418475523225695551762197379187045257227040354023085548745358568498015823669247250098474009188836650815869630140384390891387110600919668863678730176475274647349991945183646754994624712492687307022748608271029497692013750054292905651106492988335088214153422004958020410843692159665588864279542364003541088045333941551954287536931010575557703034481840120548303076438601434493225037265017593728376210353462968955612421337857419533278463412662848321174164190857531883221482565742732628817866303043845272263606794993287942319478661351432553054718216915932777847609116738824191998022406757422634739091177306843461925495979223566690008678317488168242479451224439387098799004696208606197503940908495915370797602819214855392476452699262739736877332390519179316490383965133672180177389539797635128100713094075521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2131_checks : RootChecks 2131 := by
  unfold RootChecks
  intro c
  have eq : c = 5332464706093668949752341182538014048673673732805237039082499201005572951006040374146401966761462924485529050830327114435962067548120612151192910639539147347761622942573722253493950483608227559770911590606007831167974427379256244092663371594770392042224339082494862913631986331608250553719760609077252299237442592206057342110275920140214675954325444846930175829798564060339949900042571288413590971318225001876451515335042265241589386234819353547677227905515082739859124051697447159324604325406141194732122874182356703592787043971001482955141756955268911346369723952170860125696737132107164835321575282811285791438993666130974244506051436465833360928051252301398988185013447335885908215430052001045979992626362828167115608303396410924371980659545225789059639352699314837786296142080803453004420819805567172697711424555702882672403897666900425657832164743899202318906047907823975643270483749442100732013342480112049058285096031774223346550065654158371580755572754972619491590656616383872762878243589542125742246847927225043640596574032121424108255360508107242651343263153878606655002424668965674810102589715818071986573490807205928259017498861246359797411456366982662368184174589564495061065453794397969632845127314446323074084388151585070567414062492456080465021647411694249369977805807098309416071662935937185242341012876324556119488139339464936098503866210712083800946696463023449763700075059710309077223727711991846157758012734924183401764603337820204916515839007236839582522710164388021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2137_checks : RootChecks 2137 := by
  unfold RootChecks
  intro c
  have eq : c = 83319761032713577339880330977156469510526152075081828735664050015712077359469380846037530730647858195086391419223861163061907305439384564862389228742799177308775358477714410210842976306378555621420493603218872361999600427800878813947865181168287375659755298163982233025499786431378914901871259516832067175585040503219645970473061252190854311786335075733283997340602563442811717188165176381462358926847265654319554927110035394399834159919052399182456686023673167810298813307772611864446942584470956167689419909099323493637297562046898171174089952426076739787026936752669689464011517689174450551899613793926340491234276033296472570407053694778646264500800817209359190390835114623217315866094562516343437384786919190111181379740568920693312197805394152954056864885926794340410877220012553953194075309461987073401741008682857541756310901045319150903627574123425036232906998559749619426101308585032823937708476251750766535704625496472239789844775846224555949305824296447179556104009630998011919972556086595714722606998862891306884321469251897251691490007939175666427238486779353228984412885452588668907852964309657374790210793862592629047148419706974371834554005734104099502877727961945235329147715537468275513205114288223798032568564868516727615844726444626257265963240807722646405903215735911084626119733374018519411578326192571189367002177179139626539122909542376309389792132234741402557813672807973579331620745499872596214968948983190365652571927153440701820559984488075618476917346318562825521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2161_checks : RootChecks 2161 := by
  unfold RootChecks
  intro c
  have eq : c = 4966244759125326713316460310051230759055981163685430809000971914274220309225879958035798712411395203774356330586901972476357657041512999824427916332650135595129451660973692548921285647534045912112027025414638064026808764207415510055295537779825173357710558066605462612241493846856290990225747794916156958078446418238857148317877128850868601309438650353746652444636974539924366306553195499268910820892290213961574728912713253164281496996823096226600211025695393551009822684989727250602659141091761360626782173460681646683055017116480956743603345896367832409562285944978576270580978255818751487249112951393505364133970501023320708895150047229447738200473834109864186667849726356459696046477232129355873905705625962621640049203668172400791180003010878142956308417673515936160735918284210798334722239343046371543511212389639469489831382098514983111836169607843460812145888719543791975146610056461860176188258901342795284730471700219645487656877985371622797805418032195996019608021356522918457983288531696540994799554280214983635206310108417108755796552177618483688070683883390023051763348904406348997822580594400010990513014427578009906241203529058359374675393446332460612230165479299142082282764645663993091178245203985202195201430610925956226339621928013936118242933798296609306687308295721476353771670661808164084647794138942431769788394998260714205451185079954642617094047798796975765097956228731487949587151139967000258861121474694631436620469519701045860085486441139913706595739502821137042095263799031575521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2179_checks : RootChecks 2179 := by
  unfold RootChecks
  intro c
  have eq : c = 18944720303059870579973069420056269680236744551412318454746139199349290120032806236403651094098645033929276773784263505845480564275791167543136277514076750164525801319021959491429464903007682465026958562525322204692111069516813316556150580519962972098200065866872644852605796229767955742743483714737537224115167305903843491813190951732134251821283914008127794054553888473222222543919355389667170795029793601843165317202427876145483005511562714487458080389768194393195429553946408274088512958876653139598015493242956721050472324815677477812207587800475434911965507297434144098590767882609373044010593228887578445945627216428072772579765499990263893892188393058258768721960931230391296564015320317672248480627540445791778752150223435977139205944102776119065507574743331665652221367966502374018563229915795789884610032614286306342435387033519680449814489776014178513129763487029235745035591340873184876206431966181927813455473709944326353671562139021388236257240418228134230072102953044580299313692213808216075132577057704863110375633653324542067705353460763869049341903241691677290967364900231739035883257272338909112979943952858008980717481724008023737622808251695482682152425687023704842692431051879856457436543289128121166997644847587418465956199371391052697154746239839970804929001982580094733320887229187637652007271343011595801499919884722573110394230193918772190452758021533873615638565936017944143627743301265717540211187266138578173143270567707236709920831455764441324599226008686588447934203334928800662358601888021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2239_checks : RootChecks 2239 := by
  unfold RootChecks
  intro c
  have eq : c = 16431925527766204509609826982984249407954098965757154574308020189001436801885114160837578120305043008772258294490859880034629648504720222538328063608262198453986193991667070615968781427923275290983519544255506664071866144216660825038692374001870835033799257927638330690876287470410205742175454193419682443022516402361541096842695787217636254324146858139920989289173542246774563493835193293188231748588352955575656482239295972645652497208144516497670545645555686264587179999963763537142614478272923134517468750743840398077157409509050400343340900787404905175584982153358854036788769157660464393525852022724299162809182009808352923994003488136643372889169814140291795494555035532505904916785698375504769647703924266040983626210716449908155750318872516494450506155687006097688482801592957360472538356623534673114752178135668155645218886506883360478134614865454251568113872266343012313659705786525106679425739490496151234146903026160929610417391534394293061778179550747858014551983565427837728865980750955953847089270143757482661707140838180716813526690990545389919661858244083888362450378371255650524522578797020658508149605584647633978107631010791310260963159424904107381228504722855709339450160654562280557047570455776846667058543923964542750635643163391885667903464240818786280929656217087652126281830553325804440002101110804632288966212094671337776147770725064845868991466831058699551679358072402446902203959016157510473521419282672844317270333259785351697896571082431160554063903988282643570060899524302306404197235562021668410966531344759763063242038091023763021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2251_checks : RootChecks 2251 := by
  unfold RootChecks
  intro c
  have eq : c = 4011700568302296022853961665767639015613793692811805315993168991455428906710232949423236845777598390813539622678432587899079504029472710580646499904360888294430223142496843412101753278301580881587773326234254556658170445365395709237962005371550496834423646954989826828827218620705616636273304246440352158941044043545298119346361276176180726153356166538066647775677134337591446165487107737594783141745203358294838008359203118321692504201207157348064098057996993716940229492178653207310208612859600374638053894224570409686806008180920507896323462106300025677633052283534876473825383095131949314825647466485424600295210451613367413084473507845860198459269974155344676634412850471803199442574633392457219152271465885263912018117850695778358337480193485472277955604415772973068477246482655605584115809722542644803406293490153358311821017213594570429232083707386291886746550846275149490639576608038356122906674680296911922399146246621320705668308480076731704535688366881801273083980362653280695523921081776355919699528843690791665455844931196464065802414792613620585854945860372043057238861907044836553838520214116371706091212300939363764186433352243972231680458843970729341120240410853444662951699378555244276622942005804894205824839825186655944979405069187472086890494199418648994367591849874915069893025037433057724609887966505037179923391624675619574254826837174034635984244831801440320234218279395128638233388431679079705449565254558799882146077456002283129369280049421670057144507809639317277846899297925367774462215713384196389396125816591739029111825705816348393758138021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2269_checks : RootChecks 2269 := by
  unfold RootChecks
  intro c
  have eq : c = 15303423188409027186790320075102382719474005481002064956638980832883563639489108846371600516424554408315809717859011031719511047475710718462549209229892304589959042139041303299338353265005420233107655816018121935494119435750563466026161214338495242440886104412040049853619455797979799790471283899079712520374466108494942166696019272522662071813034692909494963743885552740445885335873061132792599265080274041346885713040173028265733734898403767959839241249073004596482198685373890713921389056623841761162009789369851721522544892047578841767591331887436011038334092268123155494023830776717946299841489664022158051663247877553434040391820937522354883038597008344057756936694528472149656076715978212193371399961341420226715157004740508187707281037115041627036878984129993335985096918039915487610305060281916217054009603462804253814014500479105264393738112287087600275980189690685842478330904419091629497172068329990050973507485376820833990739091797167708223479035823371129124008103800404665739150699927430556944654574751628080999205951428209167731485041780905229895992072526443645695643851879290910926202851158586012672772263721234755570169194611526383330079875350840489735108338969625261928374097360821702105037467978686882804202422428843139438550586964368713710367180631327243783445708655833874015400028371555548571052123895664356918042723177626112267512614582725657028138140990453492432534096829967989495214036680904692479894886987910460976204213928231365697362060735403709629610091436917561637294385139180632684563505986725602681717398897520977131316473792329209876091529925664265950521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2281_checks : RootChecks 2281 := by
  unfold RootChecks
  intro c
  have eq : c = 3736187301857672653024980487085542656121583369385269764804438679903213779172145714446191532330213478592726981899172615165896251825124687124645803034641675925282969272226880688315027652589213924098548783207549300657744002868789908697793265219359190049044459084970715296293812450678662058220528295673757939544547389769272989916020330205728044876229173073607168882784558774522921224578384065623193179951238779625704519785198493228938900121680607412070127258074464012813036788421360037578464125152305117471193796232873955449840061535053428165915852511581057382405784245147254759283161810722154858359738687505409680581847626355818857517534408574793672616844972740248475814622687615270912128104486868211272314443686870172537880128110475631764472909451914459725800533234861654293236552255838742092359633857889701429201563345411194778812133906031558689877468820089746161127975998702598261311255961692292357708024494626477288453975922075398923520286083292897515497811480315217071291040966895670346472338849470350816566058288971699462696765485402628840694590278541315892576189581651280687413049775217507550342492958639163250188540947567078996623338528204683430195282068076291439235434318756167462981957363481860865487663080734102247119732038291782089489889395597830495695112458820127876817799964803191898291022551649303850354522435464930888194024213287625065310696919610756110385288327747434675911644733878903685354989424048997187474337643532827386768606916072110765957534359229421296291526229716201571605074496870271651504762203790430342216161840215082307450310984455373504905158673257877429326375325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2293_checks : RootChecks 2293 := by
  unfold RootChecks
  intro c
  have eq : c = 912155102992595862554926876729868812529683439791325626172958662085745551555699637315964729572806025047052485815227689249486389605743331817540479256504315411446037419977265793045661047995413555688122261525280590980894531950388161303172183891445114758067494893791678539134231555341470229057746165935976059459118015080388913553715900929132823456110637957423625215523573919561260064594332047271287397449032905182056767525683225885971411162519679543962433412615835940628182809673183602924429718054761991570115672908416493029746108773206403360819299929585219087501412169225403993965615676445838588466733078004250410298302643153276088261116798968455486478721917172912225540679367093572000031275509489309392654893478239788217255890651971589786248268909158803643994270809292396067684705140585630393642488734836352887988662926125779975295931129402236008270866411154723183869134765308251528640443350022532313893560667633417306751458965350439190312569844553930057494582880936332292795664298558513268181723351921472367325697824455981314134952511084626181810202704722000950335983784582832199075451605277711804282835194980264465378061754777118895659994757862471540575020036151438339657088456727579947017079434443813687863198994319849181425715829661079611691867528222126585863064565141632782426220694532029272043706677648755822840459578970930392625494192697174088210619365139344753512033283141463543923741390107154220057370464855712203973226963753131686222804422869167667470101161921245433664923395926807024317645140837468664918154834909773032767617636771260328967361080189300172095986004213348981769134600957234700521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2371_checks : RootChecks 2371 := by
  unfold RootChecks
  intro c
  have eq : c = 3018068067347141971147751647452626284318402992526779264229726559126905991941656740845160007049729452865898994902781192802359906388646416316956448370102538029300988526121203555509171033223687184037421299696839053551633564847749624759037893996206073415695605808903271692288049617318345997947776348566558708043858137542774912934661961400438482655256549486900151286546625390634203459853520299867910244731538889089787969834946262544191388125190016225589345018355160195778979372795948555069027278097140591002402498350861293459020424337647852331774871258436828460384490128354119725372941529177215470367484235636764092457137228904106107012903654722539539909725214345223920614643954623335715710196869064876612773772402845284075529070081343760150586899601540284160777440425141876432104301387580173767102588236986658798819142439973636996166657846182013650366921123596019034808996068602893553737437378202645987767373660888090038059829138714182383116355740711445998652396773482555044704901235786022832203753784251774030176810364965760112062034744325043042762153943535035749619097722531703612290745763094022868911721158025868677191251453389522010723693900523075802178668360856231697286656177915904023843804508108466034568735357390324175331259357798334660652476157913464038721377735483543622617041837728514956866096504147866983584767572068886555643439964466956079333682453906480858066409771132386142290202038115756064294423410582849258992399441838508740921958383959600619015016326736949795781721033701115746492701051750598191013561487654439931337108896297660747071898896800945629491450448402451661975179808284959065109259619697126859662790939372219630361845095952351888021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2377_checks : RootChecks 2377 := by
  unfold RootChecks
  intro c
  have eq : c = 47157313552299093299183619491447285692475046758230926003589477486357906124088386575705625110152022701029671795355956137536873537322600254952444505782852156707827945720643805554830797394120112250584707807763110211744274450746087886859967093690719897120243840764113620192000775270599156217934005446352479813185283399105858014604093146881851291488383585732814863852291021728659429060211254685436097573930295142027937028671035352252990439456094003524833515911799378059046552699936696172953551220267821734412539036732207710297194130275747692683982363413075444693507658255533120708952211393393991724491941181824438944642769201626657922076619605039680311089456474144123759603811790989620557971826079138697074590193794457563680141720020996252352920306274066940012147506642841819251629709180940215110977941202916543731549100624588078065104028846593963286983142556187797418890563571920211777147459034416343558865213451376406844684830292409099736193058448616343728943699585664922573514081809156606753183652878933969221512661952590001750969292880078797543158655367734933587798401914557868942042902548344107326745643094154198081113303959211281417557717195673059409041693138378620270104002779936000372559445439194781790136489959223815239550927465598979072694939967397875605021527116930369103391278714508046201032757877310421618511993313576352431928749444796188739588788342288763407287652673943533473284406845558688504600365790357019671756241278726699076905599749368759672109630105264840559089391151579933538948453933603096734586898244600623927142326504650949172998420262514775460803913256288307218362184504452485392332181557767607182231108427690931724403829624255498250325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2389_checks : RootChecks 2389 := by
  unfold RootChecks
  intro c
  have eq : c = 11513016003979270824996000852404122483514415712458722168845087276942848174826266253834381130408208667243572215663075228890838265947900452869249146919641639821247057060704054090534862645048855529927907179629665579039129504576681613002921653733085912382872031436551176804687689275048622123519044298425898391890938329859828616846702428437951975461031148860550503870188237726723493422903138350936547259260325962409164313640389490296140244007835450079305057595654145033946912280257982464099988090885698665628061288264699148021775910711852464034175381692645372239625893128792265798084035984715330010862290327593857164219426074615883281756987208261640700949574334507842714747024363034575331536090351352220965476121531849991132847099614501038172099684148942124026403199863975053528229909468002982204828598926493296809460229644674823746363288292625479318111118788131786479221328997050832953405141365824302626676077502777443077315632395607690365281508410306724543199145406656475237674336379188624695601477753645988579470864734519043396232737519550487681435218595638411520458594217421354722178443004966823077818760521033739765896802724416816752333427049724868019785569613861967839380860053695312590956895859178413522982541493951126767468488150781000750169663077977996973882208768781828394382636404909190967049013153640239652957029617572351667951354844920944516501169028879092628732337078599495476876075890028976685693448679286381755799863593439135516822656188810732341823640162418173964621433386616194711657337386133568538717504454248199200962482056799548137939067446903021352735330384836012504482955201282345066487349013126857222224391705979231378028278716859252502520879109700521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2473_checks : RootChecks 2473 := by
  unfold RootChecks
  intro c
  have eq : c = 595208976906524009235744374313493109715891406298185046521317411149072326751283555531079286229346577110663029190704238854673167927785440475791786955824556066291424566751067255718441686672984531401826758030875285543979632803194248584186005059620994068279298879426222570874643253471624541492260882975255310834545912020889008408668063880774785174056264765039932987609233897926836283424546574694914106959687169322700129235101543296940674757016472106456436933234329375436882945159210690378877614061501074728099889947676602526212531081684165113691261212068846394501947809148392931765533218290083152793712034139692149563829402953764308250777454100530173385614161533402868257338110692141741670487064293170728676581688440938820745833041316078507006567339963362962263999199006236167293539196915939756258971665788624613899707251347059469217285615328505698310772732004138274895755158852273449363252388360223463287898695813080759687340906720315226821380532215432149918273783547137481862753744187641814214344926873464234505667446461315135549325657659115424768665379548894622882308960633852923973684886720434895652077363040011639843361061681980082284482486393573153573059134297238952671775221779088932351699745788714805373750698545892172262376033509777082106092132055645080602771271174490753180170857626576148028242987038486953354632497209696135740522122769565618220979864331991999418078510209250158902125111099063803486769292243509483046474535129910870042107777775212512131952063195054258504817495915093100422602141639071274678069519114051338782307966962796191928542054223538757180725906628943411975867303769675544426788752449116735042285842424858906285019119197901263945138462168479003092057161338723104739475052345672641725589831670125325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2503_checks : RootChecks 2503 := by
  unfold RootChecks
  intro c
  have eq : c = 554331556806828835267335525074501624066281510794707617276643785786882347195673320005721679170938746175414909786269291168705716661909074034347931813285272630202979377239073864853420934335314232298942988767172475852053270491952308066362519804035307903102877437534018020028847505777724591542278307467005505072461359222316190980996996053284765383281060275658902700626509169048477228194984211302282388284511090556811661678460932613295200054549120465718616669284486561489182473308602990935442609769758837975654648568180019526009011158425514692153093602572424704676445395823934051921156438337716416263684662189047922905375624963794190670156343002366063544167356131042231113964794848246259307942413066672839854454331510643307814219073686821858404732625897380488239227979449775225756260749805662553998615281459525799285347807544338953883653148383373113638509746644774707868467233006165781396676216609984136454666681413613967306298116892869795506243158332474669365467302079440543300242856319660147851654260301463524350586763081434309062851274068574816704416069713323025854592174881932254856158873737263396058303642123948447260410582350548433404865196341251166139784394108912863462954034823075805186945708271781732676318565891955208277680011009589845413427922926512621904510325914705873634825328017190236624556581525585570702918336922019846495727191464570926708150528680525719577519698263378961851936868484191413490818154293586949861119068348697265649314762815099686507090985025329756089316211561759096032569316810994664838602318534675369767758964526277214222161149814295356330206530754401732213671602094243787626539126456823884548885601037050510090793593970966771193908957921414638955199309940192014667647939497300090012689895620686305240572740634282430013021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2521_checks : RootChecks 2521 := by
  unfold RootChecks
  intro c
  have eq : c = 2114607074000659314221708393381124969735265772990065068346572058818368328840916900656592098888163551999721182961537518191168657920490547311202742818013277550517957219082160434163745629636055878825923876827897933395588952987488968148660735336438399898921499014030525283923521063910387388390649061077138920106740414513840450214374527180804311307071915724406824877267872501558216965465485425194863846910518991687056204522937517598324585169025880682825533558977075811344842808947002376310129584387812950041407198212356641868625683435155924576389669809617708986955434401794182021793962243414750733427752159839812938329222202162911188774705287942375425507230209850472378211840800660119092208642627970401153009240461390088301903606695887839730853014472569963410336410444068051245713274955008173194879971624219992825642958860566478553328144639523975805810965525225733596300000125908530355059342256965576692408243871359306210732643573352317029976818688707255055868024071042787717057200837401047316938988724904874894525858928991067157985119911455439822023071554997722724359863948371628779816279883336118301614012306686204709092752770807450994128666673054699577864778114734317258693519725124648304698736985289694719987177146499462922201843303717002278951369945245790946596185020121406073130894958561669298647142721273748667537377689064101587279232755525859553177454104158499601659849923184886786849734758316770223582527749227855491108394883532322943303355265865706201580394687749213241917862745520626434450413958782175692896279596461011389800105913262471062554020499474698472328973887460333756308256538750624800211102014376922167010824588916971245158361793407313427711139518438013606854245414505737360640136487950516090441474516375298710787096941506509513904651006062825521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2539_checks : RootChecks 2539 := by
  unfold RootChecks
  intro c
  have eq : c = 8066585823061597115408738683247089270535529224357853196512497172616456332553546526552551646759657104491123897405767510189699775392496289486704798957875356866905049206093446480422003286880706324866958148299781545240741550397830841631548825593713378520666118675348378310865482574121045640528293842609935455729447992377626229150293453906266446331298506639125155934401979452355258809911672306804137599603725401638245409099340505975054112125495455485632070766361525769595500217235574250450628602553607750096920769547869269823553785076736162477072409857245288799115884406258323752570961927088740285597809447631122353855980690623898272608586456079007818249626960183991921279299929275966996035166274911503421818696828422883231748987945128783152973230257301190987916604782364087088444804973633473186035048004989596655437312547937311375916079099746611808055746174719747910690308097490426464307183292257601518280959592282509653978895467194812889010691408947963927719208034678603046635440206150235431438403033847331598380504337276714927616576810666808403103147716513529679717498582350268477692718060821984487968491770500964008685122569303325630678812687128828345736610850274342570089415455339997500224063817175654296826084695813991249854443755023964992337684422476924692520847397313713352702693781134297556484766850562090559148321872955709790341311475852430546483818451532362372054481213321253917120875390307503599481688496505186047013835462693492673123761237585854345628336668965199439689112646181588876535087428215697070679777513355298575592445042657741785255510328196329011264701413956961655838991312983035279125602777011574428599642139118084889062354253415349684567030023338369777123433740637731020508333160211624490514658036709971278332126394296682410830120109797765811284383138021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2551_checks : RootChecks 2551 := by
  unfold RootChecks
  intro c
  have eq : c = 1969381304458397733254086592589621403939338189540491503054808880033314534314830694959119054384681910276153295265079958542407171726683664425465038808075038297584240528831407832134278146211109942594472204174751353818540417577595420320202349998465180302897001629723725173551143206572520908332102988918441273371447263764068903601145862770084581623852174472442665023047358264735170607888591871778353906153253271884337258080893678216565945343138538936921892276943731877342651420223528869738922998670314392113506047252897770953016060809750039667254006312804025585721651466371661072405020001730649483788527697175566980921870285796850164211080677753664018127350332076169902656079084295890379891398016335816265092455280376680476501217760041206824456355043286423581034327339444357199327344964265984664559337891843163245956375133773757660135761498961575148451109905937438454758376000363873648512495920961328495674062400459597083490941276170608615481125832262686505790822274091455821932480519079647322128516365685383691010865316717947980375140822916701270288854422976935956962279927331608515061698745317867306632932561157461916182891252271319734052444503693561607845852258367759416525736195151366577203140580365149974811055833938962707483995057378897703207442485956280442509972509109793298999681098909740614376163781875510390417070769764577585532546747034284801387650989143643157239863577471009257109588718336792870967209105592086437259237173509153484649355770894983971100668132071581894455349767134176971810324079154222917646430056971508441306749277992612740540896076219806887515796243641836341757566238521248847442774115481341413232334506620626193618738831400231856583747564291594183868025815585383549928792275442291135379555184743645331624054295482588479206572292431095168770601352055867513021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2557_checks : RootChecks 2557 := by
  unfold RootChecks
  intro c
  have eq : c = 30771582882162464582095103009212834436552159211570179735231388750520539598669229608736235224760654848064895238516874352225112058229432256647891231376172473399753758262990747377098096034548592853038628190230489903414694024649928442503161718726018442232765650464433205836736612602695639192689109201850644896428863496313576618767904105782571587872690226131916640985114972886487040748259247996536779783644582373192769657513963722133842895986539670889404566827245810583478928440992638589670671854223662376773531988326527671140875950152344369800843848637562899776900804162057204256328437527041398184195745268368234076904223215575783815798135589901000283239848938690154729001235692123287185803094005247129142069613755885632445331527500643856632130547551350368453661364678818081239489765066656010383739654560049425718068361465214963439621273421274611694548592280272475855599625005685525758007748765020757744907225007181204429545957440165759616892591129104476652981598032678997217695008110619489408258068213834120172044770573717937193361575358073457348263350359014624327535623864556383047839042895591676666139571268085342440357675816739370844569445370211900122591441536996240883214628049240102768799071568205468356422747405296292304437422771545276612616288843066881914218320454840520296870017170464697099627559091804849850266730777571524773946042922410700021682046705369424331872868397984519642337323724012388608862642274876350582175580836080523197646183920234124548447939563618467100864840111471515184536313736784733088225469640179819395417957468634574070951501190934482617434316306903692839961972476894513241293345554395959581755226665947284275292794240628622759121055692056159122937903368521617967637379303785798990305549761619458306625848366915444987602692069235862012040646125872929890950521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2617_checks : RootChecks 2617 := by
  unfold RootChecks
  intro c
  have eq : c = 26690093609326643269998634828640867615097558722724538824599441146183855312857086818728795406912303711578159820629117069041701166267337386746222343561635020718411785581826746614317755231783433529853453462640866785718618222353622599591455136497033415737099209447500893843619439000764934765462095893557643938959255798798444174094096717645012765169386924807914813506238918625133039280258914757498044607566900475800032771426000441824593914496559630003366467658516325032572639002787505566805195551652025977967055265649531640236091041336629102639254337012815216313103842406658995162490146466628507061938841972051553588875432584580173041124743693164496595483661226912634336674540618784898919800449225813520784102867707583029264112601652712012383186202273957471747171045390130823502907041431614363471754419882041158109943110193439597329860957076042893716800827562621724900123972896372822603487444362482768887244477015019756783268144728770709606876883967633143229949281253244282670427339850173749203012380828490164735200514967946737101904520482181669197941634128468297033495389030327198671837254664508384699918619512794741612282039246814717117572834043624004885824700595596052010728880436417432040623636993648706454091170015438781296481503591288827863088867940628558512153948151617473529750524845944364537113669456039376443624448387279272909162026775768249855435131344194424628830296026744013338589705152542251421403584374089256061962274788821224134239919120939920963969607985518592199792493976459174784742195537371537123112639374056791366685325331132584417627007572956859321323185979278347391941185182211258541685101846465503675760756277814196124689711254175507638212533078524295942818552747796705434631617338639592530631595436469096551736428542703429163745591145107690863488020023106790909245383148819715420548466984958698352177937825521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2659_checks : RootChecks 2659 := by
  unfold RootChecks
  intro c
  have eq : c = 6068624681876518313856339507001591213133351339530358660476722695007960126726422190297124736142064582868024404121824106605731950882577026901849954711368586849496702048287885785229663095329541085869426174813467420271676524488071345238371381241684824939761531242652584715783504862148432668041572445317261540130688399312576660598573816433830135149352582813643224086772288188770526012435519705263242169068439688044243842211017281857628839701774184050774799211129976591240083280987961544907465293284082230904244912755878349397810561944568031012580453764898087755023844330630480536112860697046132159343606411323788413227574115940154352102750566055987427599498284260479144148698792101845110619353642008154743985612119009381163803618995350919336302968593817575253335927616292525158975659322007769213031319823594721608502166007710820242632725484336991420787132383934869017167323567349017731314107632552524793764968538885058656721445169926189375218401430091294794226378429185452357712015293639922038667550811735546798263502516407865437464470342588735820286645805133115807960936997534917889387828532678300848583289624183349044933956803746404402221022347390318119738526683157954723976417980433650891569331405127901792659752121707875016109370242540723634894872689216881215578257104338598203355678571357285485899790150151460794319165958604406321037919673419366939796221082404923579094951498233061406287948819349879027277798826182619464353200507689785839429514253638426672289280755994375840553514985108262131857872085986750135614929462021061992046571806698144523040129473192077812501153398279336077380590991699877700212960427612757411170777294913522410909015719465857645948866110876291700792206199320550111822653284125315742728979657037847698970024008009074615016650374197454508132072993045492446355043091175438216975741621572228348708890240577792004235864927371342976888021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2683_checks : RootChecks 2683 := by
  unfold RootChecks
  intro c
  have eq : c = 361718218438417811027547091662978602238497217865607658653063934743878848953629862683840080269698177747012639291395193732126471452866615468373891992054497411817115667360298978401998465974899595133628021169511522070865423946861704900167666747670461233840079977670465988861531309017445604088400152046517225511711144406353036200915206458200820395311867166378690247939365398214490772034854871348335872236993294241681327951611118427373697739945303443120408011146186387016778187810657116467205601530318393165126139685861965978015098687682630480085638389879351124466886778511433633334211152615912685355163002689110542132113821264514586454793844583987440323799746290473886975568460947385138906201937318334266184902913511358568895078837594444712180076157678221181233878589647562811313608844399915290655572403883619404345879912836004510082764952441274608420558713909081758091886256179154976088649489435704040155706914596859136624422381515871845198774423008638310088299419235316059453011470654006125847551274999114680186718852305881109086541553890033711212077486821002710340078890176708572470416339199441721950965501319369616802570629343176150454343697273154146655710141847011728523756145264723950121958935566419469872698314291708172327838554533763148480348151279501987432137555142557513913850699148016302937256702789751338620136139309668917717809657658300813424362008714969371503290623321119630711552430352561415867674280773557392618250877123462309803337708332444827097015425920151224169344603127733596078030591367885478473599521042171835425291765135416062059410183023934233933755957977732186161314904195062977088270212865636194418119030887694502527059061495414831992916232995765906619561088044676191319385366685707315369187573017945748506189823628012813032665871035900980718855440202086713692846482466187370835288859699501296800904884372817993416539724312504707389355947573979695638021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2719_checks : RootChecks 2719 := by
  unfold RootChecks
  intro c
  have eq : c = 5263692851271739506447150658102743942268676151661313759585957955916511840094315451043659126585381130964562752217100841984596211883277508144585473812978269587869227214255064295168245239982200948486978030552731391375206642942236865931302116189478856305360095250514364872091847195660311322548661730929121047836250282217996372505370621485065499950896878237525965202648736859766224690754532222466308627001028715191661146696585906136514644312342038656358025198950583391950613990930390958488069031304889259119607445403554680204471495929212403717765677573033479340183647269607661777033516447640616175415387299859293010844177061000876513641470877104256073999564196717603582882561909316939111248967489785489541608009509383679962703591992532088074659639935681788210551583173911244540265890018780414402944332743698314943261792546196440672542157007283452671553222373900378560820336223393023481019910678670625786700211968809295454767159848646724206610443405350645627015902125790541459762774621107471842661489426960392741409579354598552295451249721955300064467555593306354572124530243697642763005807343862277367602881005141092708837395611672780803264230741088309829584761491380220519549855747969180085375540301413558625393464379765037626607788181481928746221065394340286546970856654553172322831970801751832229452799988062926256972949185141899473351217714055394949163921537037376714627180238619907041888690296801526213933164847164260465335259172184484629591136884591030351250307662414724824620419576643814741372343143562982418714084212001352504380218526572804869784306837012034286945068131575421810867772789716589280408082600706783624163931103069546261788623254621268017114434522165769982087092474753098086794276120573446902114484299351835921787858003925252895462703178577081136155981806253646408627486125132234459092270985995147156076635064860136385200017311035549317448108159791149892233382464231302340825398763021 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2749_checks : RootChecks 2749 := by
  unfold RootChecks
  intro c
  have eq : c = 4902195978231485473408504070809803849336389593464614599557554308247297853319268162402938237958942661960202038490307370186407316367400352046438934107290831941989462090893708444357146732492559541470350726091052770032739865539816083322560522881782479868605821626739916272546953703891775871206691238031835339810932317951690752529884336036690976424978001264413786309444100465407804297986004708769087332301799873999935711451420473061981279693862459302281984313345126241399547076719245834730629838355713765248290677930744998347453303569194305425291580681720263641498654400564415172704976468943633302501763496416893797781483327039402456620215323850750992074202929360422848614456047599147177533216299289362078167506968028545344903685145575635204706005692185636805884151881478023287156494351830719414115261979120145499018759044070207208899927332329985379756635403167808950711354821355103963073259851588519091438699484625175087495855846113268478410731447255840177662579459874463695811829176831498595570669907108315025837700212931774831797228867146465987402531870926129233208047453032473812816485151520257226752937776167963360284823562645149233997083027929356162980908054281231499789148334385063578724433017348459572897725160946173245653312822321363488418111013565479355837084962570268961444469915471814786505699146597577498269220055213104443020390080339643125574962736142218778493982030656102152437614553423157161039453788813446150473560366951380511365027059420040204422834946228866302054766171280122121211460925231671350741837371141978077944571642738585239075410027999462827057641122094748365569648137052160948894994892838209517452801673737863322523071667758066223109545672466764209873129124523231840500865243909365406366516183458115832682566720922713070607467720822506711032224638623787470746306819033096040684982189904104132276619844939686716720477967556146269150179028316540543207323610998040382587722281944782783587773640950521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2797_checks : RootChecks 2797 := by
  unfold RootChecks
  intro c
  have eq : c = 17416098708023801128094391084778905029879999210125925655594707238006783190511115444120584918007007011767235974596372366059452887893855972998973890168240188607702599522375338538740929310551164879933419364345513607022794621811869160845846674880670263507219252214283913362702640284466951467858177828531421979402197727721424600595001436561982815565052367163949704964821664764712509658245681651923630299101119597082514585833551994163248649605657402980376901927233483893784960644947708753458321376526334366191017998668915106277144756920429477365855961614188145039956106076901730164880804597315607304969956801759045808997979517014451490624847891733221388485485652212584457083920766248564779961385437763120187666412761119777545472989095201069192974350458007523932778866116699217368891419084174001647068273183265835864896896524350492572707790843118350848885126691697454328929079357220302750424635901497506621064912780472777908954128087207168385968470571099829334338620369757903801441859943222917890077887318186054080505088183385619628741483449894879198192156873851847483109791358772873383090332138750459118458514411173479744422904369987567584122285168495225217742856409164287966679112906778440996633722965286706500257186153199644869194574505120568689229227081105049122687535723380381687677491397436621364056816029366734349072558725925945719198715552308140976744833267780943154768572009971102518611070853975623013239206886785290430714071756850744461662213280632870054002250079708127479899694987182535474841887880016853354241268089957295039285766487817089537328065873109973534332230549973802047139941383065892029318159802777932716298897992636310485618877193864997192596695443238147795288487616443375715749884747329777945760000731418826918721857740460425640831472978300477589045501640270385730766757671379338179509169712503450470381309304953584830572587689645112153691922530344060302835357884269883692907833541400402962962962906170079809461033922464897235234578450521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 4000000 in
private theorem root_2857_checks : RootChecks 2857 := by
  unfold RootChecks
  intro c
  have eq : c = 15106057644369113725306411660768723453467098786119215312810221163100975880307706923043838917123354001973593147171621610107492071536444665397711908043573866666528688758992219602230012735897377099067977333385273681061809256987474616618991290762390059937442289053521124258651562002597541305730867642931529083902794069230027772759822193642308490635569786338749617153628308049908177868597068716566651692870537277114356156307264917249042487928289808605719029700077581703809293527235754721215547719438630740003951315420060915494259547280459542664215988340231087497207105166485115667410897390579924922668662858187554374511298302583051341774947235370806463976884510315247930441821087734423339315839444343889271376452054368251473493748016780719231068287661610558628137434171358214973153645432358759034010651705533450372354820523011856095361117975557587290382227904626684316631116953098381032482285577561639308926636615364855466403973336542821194792138454667520161502966184878096572581865997978339379440970121995907183170660007831570908980771622809740477130915967337316636797699963602811624218482648317247936437762038918465379667026614654886856987142982208121801248175774711857115537646476988894482374021851079070547869605747534319022460659689561173522576546687360776329955444379094990018928035440390190081349372522792907880498854416717208307834315356422400109617122366205534777686633066451275911506900833845507524758755990902390374803064343511454071437687535766547208481444946905874575273239455981806144935469700411230989934841745546841573146773583643633022163878480278639075625796281040528034420677100957673020148255666939296409499464753641981359255361602963484487190024901958954567448157824512286226880772253945860472829077560309405970086439729687896629139563247409547970747432273320985776267654710786190133943772504358316810508131460827328128454321168367129180145418928339681298822631369078546986855210392496423404756561182310930892149150874732234056704321306063177933938964277634416551639636357625325521 := by decide +kernel
  have composite : ¬ c.Prime := by
    rw [eq]
    apply composite_of_fermat (by decide +kernel)
    reduce_mod_char
    decide +kernel
  exact ⟨by decide +kernel,composite,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private def rootGroup0 : List ℕ := [907, 937, 991, 1009, 1021, 1039, 1051, 1171]

private theorem rootGroup0_checked {p : ℕ} (h : p∈rootGroup0) : RootChecks p := by
  simp only [rootGroup0,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_907_checks
  · exact eq.symm ▸ root_937_checks
  · exact eq.symm ▸ root_991_checks
  · exact eq.symm ▸ root_1009_checks
  · exact eq.symm ▸ root_1021_checks
  · exact eq.symm ▸ root_1039_checks
  · exact eq.symm ▸ root_1051_checks
  · exact eq.symm ▸ root_1171_checks

private def rootGroup1 : List ℕ := [1213, 1231, 1279, 1303, 1459, 1489, 1579, 1609]

private theorem rootGroup1_checked {p : ℕ} (h : p∈rootGroup1) : RootChecks p := by
  simp only [rootGroup1,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_1213_checks
  · exact eq.symm ▸ root_1231_checks
  · exact eq.symm ▸ root_1279_checks
  · exact eq.symm ▸ root_1303_checks
  · exact eq.symm ▸ root_1459_checks
  · exact eq.symm ▸ root_1489_checks
  · exact eq.symm ▸ root_1579_checks
  · exact eq.symm ▸ root_1609_checks

private def rootGroup2 : List ℕ := [1657, 1741, 1747, 1759, 1831, 1861, 1933, 1993]

private theorem rootGroup2_checked {p : ℕ} (h : p∈rootGroup2) : RootChecks p := by
  simp only [rootGroup2,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_1657_checks
  · exact eq.symm ▸ root_1741_checks
  · exact eq.symm ▸ root_1747_checks
  · exact eq.symm ▸ root_1759_checks
  · exact eq.symm ▸ root_1831_checks
  · exact eq.symm ▸ root_1861_checks
  · exact eq.symm ▸ root_1933_checks
  · exact eq.symm ▸ root_1993_checks

private def rootGroup3 : List ℕ := [1999, 2011, 2053, 2113, 2131, 2137, 2161, 2179]

private theorem rootGroup3_checked {p : ℕ} (h : p∈rootGroup3) : RootChecks p := by
  simp only [rootGroup3,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_1999_checks
  · exact eq.symm ▸ root_2011_checks
  · exact eq.symm ▸ root_2053_checks
  · exact eq.symm ▸ root_2113_checks
  · exact eq.symm ▸ root_2131_checks
  · exact eq.symm ▸ root_2137_checks
  · exact eq.symm ▸ root_2161_checks
  · exact eq.symm ▸ root_2179_checks

private def rootGroup4 : List ℕ := [2239, 2251, 2269, 2281, 2293, 2371, 2377, 2389]

private theorem rootGroup4_checked {p : ℕ} (h : p∈rootGroup4) : RootChecks p := by
  simp only [rootGroup4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_2239_checks
  · exact eq.symm ▸ root_2251_checks
  · exact eq.symm ▸ root_2269_checks
  · exact eq.symm ▸ root_2281_checks
  · exact eq.symm ▸ root_2293_checks
  · exact eq.symm ▸ root_2371_checks
  · exact eq.symm ▸ root_2377_checks
  · exact eq.symm ▸ root_2389_checks

private def rootGroup5 : List ℕ := [2473, 2503, 2521, 2539, 2551, 2557, 2617, 2659]

private theorem rootGroup5_checked {p : ℕ} (h : p∈rootGroup5) : RootChecks p := by
  simp only [rootGroup5,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_2473_checks
  · exact eq.symm ▸ root_2503_checks
  · exact eq.symm ▸ root_2521_checks
  · exact eq.symm ▸ root_2539_checks
  · exact eq.symm ▸ root_2551_checks
  · exact eq.symm ▸ root_2557_checks
  · exact eq.symm ▸ root_2617_checks
  · exact eq.symm ▸ root_2659_checks

private def rootGroup6 : List ℕ := [2683, 2719, 2749, 2797, 2857]

private theorem rootGroup6_checked {p : ℕ} (h : p∈rootGroup6) : RootChecks p := by
  simp only [rootGroup6,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq
  · exact eq.symm ▸ root_2683_checks
  · exact eq.symm ▸ root_2719_checks
  · exact eq.symm ▸ root_2749_checks
  · exact eq.symm ▸ root_2797_checks
  · exact eq.symm ▸ root_2857_checks

private theorem roots_covered : ∀ p∈remainingExponents, RootChecks p := by
  intro p h
  have split : remainingExponents = rootGroup0 ++ rootGroup1 ++ rootGroup2 ++ rootGroup3 ++ rootGroup4 ++ rootGroup5 ++ rootGroup6 := by decide +kernel
  rw [split] at h
  simp only [List.mem_append,or_assoc] at h
  rcases h with h | h | h | h | h | h | h
  · exact rootGroup0_checked h
  · exact rootGroup1_checked h
  · exact rootGroup2_checked h
  · exact rootGroup3_checked h
  · exact rootGroup4_checked h
  · exact rootGroup5_checked h
  · exact rootGroup6_checked h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_907_checks : AvoidSmooth 907 := by
  have ord : orderOf (2:ZMod 907) = 906 := by
    apply order_two_of_list (by decide) [2, 3, 151] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_937_checks : AvoidSmooth 937 := by
  have ord : orderOf (2:ZMod 937) = 117 := by
    apply order_two_of_list (by decide) [3, 3, 13] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_991_checks : AvoidSmooth 991 := by
  have ord : orderOf (2:ZMod 991) = 495 := by
    apply order_two_of_list (by decide) [3, 3, 5, 11] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1009_checks : AvoidSmooth 1009 := by
  have ord : orderOf (2:ZMod 1009) = 504 := by
    apply order_two_of_list (by decide) [2, 2, 2, 3, 3, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1021_checks : AvoidSmooth 1021 := by
  have ord : orderOf (2:ZMod 1021) = 340 := by
    apply order_two_of_list (by decide) [2, 2, 5, 17] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1039_checks : AvoidSmooth 1039 := by
  have ord : orderOf (2:ZMod 1039) = 519 := by
    apply order_two_of_list (by decide) [3, 173] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1051_checks : AvoidSmooth 1051 := by
  have ord : orderOf (2:ZMod 1051) = 350 := by
    apply order_two_of_list (by decide) [2, 5, 5, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1171_checks : AvoidSmooth 1171 := by
  have ord : orderOf (2:ZMod 1171) = 1170 := by
    apply order_two_of_list (by decide) [2, 3, 3, 5, 13] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1213_checks : AvoidSmooth 1213 := by
  have ord : orderOf (2:ZMod 1213) = 1212 := by
    apply order_two_of_list (by decide) [2, 2, 3, 101] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1231_checks : AvoidSmooth 1231 := by
  have ord : orderOf (2:ZMod 1231) = 615 := by
    apply order_two_of_list (by decide) [3, 5, 41] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1279_checks : AvoidSmooth 1279 := by
  have ord : orderOf (2:ZMod 1279) = 639 := by
    apply order_two_of_list (by decide) [3, 3, 71] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1303_checks : AvoidSmooth 1303 := by
  have ord : orderOf (2:ZMod 1303) = 651 := by
    apply order_two_of_list (by decide) [3, 7, 31] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1459_checks : AvoidSmooth 1459 := by
  have ord : orderOf (2:ZMod 1459) = 486 := by
    apply order_two_of_list (by decide) [2, 3, 3, 3, 3, 3] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1489_checks : AvoidSmooth 1489 := by
  have ord : orderOf (2:ZMod 1489) = 744 := by
    apply order_two_of_list (by decide) [2, 2, 2, 3, 31] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1579_checks : AvoidSmooth 1579 := by
  have ord : orderOf (2:ZMod 1579) = 526 := by
    apply order_two_of_list (by decide) [2, 263] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1609_checks : AvoidSmooth 1609 := by
  have ord : orderOf (2:ZMod 1609) = 201 := by
    apply order_two_of_list (by decide) [3, 67] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1657_checks : AvoidSmooth 1657 := by
  have ord : orderOf (2:ZMod 1657) = 92 := by
    apply order_two_of_list (by decide) [2, 2, 23] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1741_checks : AvoidSmooth 1741 := by
  have ord : orderOf (2:ZMod 1741) = 1740 := by
    apply order_two_of_list (by decide) [2, 2, 3, 5, 29] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1747_checks : AvoidSmooth 1747 := by
  have ord : orderOf (2:ZMod 1747) = 1746 := by
    apply order_two_of_list (by decide) [2, 3, 3, 97] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1759_checks : AvoidSmooth 1759 := by
  have ord : orderOf (2:ZMod 1759) = 879 := by
    apply order_two_of_list (by decide) [3, 293] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1831_checks : AvoidSmooth 1831 := by
  have ord : orderOf (2:ZMod 1831) = 305 := by
    apply order_two_of_list (by decide) [5, 61] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1861_checks : AvoidSmooth 1861 := by
  have ord : orderOf (2:ZMod 1861) = 1860 := by
    apply order_two_of_list (by decide) [2, 2, 3, 5, 31] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1933_checks : AvoidSmooth 1933 := by
  have ord : orderOf (2:ZMod 1933) = 644 := by
    apply order_two_of_list (by decide) [2, 2, 7, 23] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1993_checks : AvoidSmooth 1993 := by
  have ord : orderOf (2:ZMod 1993) = 996 := by
    apply order_two_of_list (by decide) [2, 2, 3, 83] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_1999_checks : AvoidSmooth 1999 := by
  have ord : orderOf (2:ZMod 1999) = 333 := by
    apply order_two_of_list (by decide) [3, 3, 37] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2011_checks : AvoidSmooth 2011 := by
  have ord : orderOf (2:ZMod 2011) = 402 := by
    apply order_two_of_list (by decide) [2, 3, 67] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2053_checks : AvoidSmooth 2053 := by
  have ord : orderOf (2:ZMod 2053) = 2052 := by
    apply order_two_of_list (by decide) [2, 2, 3, 3, 3, 19] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2113_checks : AvoidSmooth 2113 := by
  have ord : orderOf (2:ZMod 2113) = 44 := by
    apply order_two_of_list (by decide) [2, 2, 11] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2131_checks : AvoidSmooth 2131 := by
  have ord : orderOf (2:ZMod 2131) = 2130 := by
    apply order_two_of_list (by decide) [2, 3, 5, 71] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2137_checks : AvoidSmooth 2137 := by
  have ord : orderOf (2:ZMod 2137) = 1068 := by
    apply order_two_of_list (by decide) [2, 2, 3, 89] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2161_checks : AvoidSmooth 2161 := by
  have ord : orderOf (2:ZMod 2161) = 1080 := by
    apply order_two_of_list (by decide) [2, 2, 2, 3, 3, 3, 5] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2179_checks : AvoidSmooth 2179 := by
  have ord : orderOf (2:ZMod 2179) = 726 := by
    apply order_two_of_list (by decide) [2, 3, 11, 11] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2239_checks : AvoidSmooth 2239 := by
  have ord : orderOf (2:ZMod 2239) = 1119 := by
    apply order_two_of_list (by decide) [3, 373] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2251_checks : AvoidSmooth 2251 := by
  have ord : orderOf (2:ZMod 2251) = 750 := by
    apply order_two_of_list (by decide) [2, 3, 5, 5, 5] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2269_checks : AvoidSmooth 2269 := by
  have ord : orderOf (2:ZMod 2269) = 2268 := by
    apply order_two_of_list (by decide) [2, 2, 3, 3, 3, 3, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2281_checks : AvoidSmooth 2281 := by
  have ord : orderOf (2:ZMod 2281) = 190 := by
    apply order_two_of_list (by decide) [2, 5, 19] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2293_checks : AvoidSmooth 2293 := by
  have ord : orderOf (2:ZMod 2293) = 2292 := by
    apply order_two_of_list (by decide) [2, 2, 3, 191] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2371_checks : AvoidSmooth 2371 := by
  have ord : orderOf (2:ZMod 2371) = 2370 := by
    apply order_two_of_list (by decide) [2, 3, 5, 79] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2377_checks : AvoidSmooth 2377 := by
  have ord : orderOf (2:ZMod 2377) = 1188 := by
    apply order_two_of_list (by decide) [2, 2, 3, 3, 3, 11] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2389_checks : AvoidSmooth 2389 := by
  have ord : orderOf (2:ZMod 2389) = 2388 := by
    apply order_two_of_list (by decide) [2, 2, 3, 199] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2473_checks : AvoidSmooth 2473 := by
  have ord : orderOf (2:ZMod 2473) = 618 := by
    apply order_two_of_list (by decide) [2, 3, 103] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2503_checks : AvoidSmooth 2503 := by
  have ord : orderOf (2:ZMod 2503) = 1251 := by
    apply order_two_of_list (by decide) [3, 3, 139] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2521_checks : AvoidSmooth 2521 := by
  have ord : orderOf (2:ZMod 2521) = 1260 := by
    apply order_two_of_list (by decide) [2, 2, 3, 3, 5, 7] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2539_checks : AvoidSmooth 2539 := by
  have ord : orderOf (2:ZMod 2539) = 2538 := by
    apply order_two_of_list (by decide) [2, 3, 3, 3, 47] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2551_checks : AvoidSmooth 2551 := by
  have ord : orderOf (2:ZMod 2551) = 1275 := by
    apply order_two_of_list (by decide) [3, 5, 5, 17] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2557_checks : AvoidSmooth 2557 := by
  have ord : orderOf (2:ZMod 2557) = 2556 := by
    apply order_two_of_list (by decide) [2, 2, 3, 3, 71] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2617_checks : AvoidSmooth 2617 := by
  have ord : orderOf (2:ZMod 2617) = 1308 := by
    apply order_two_of_list (by decide) [2, 2, 3, 109] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2659_checks : AvoidSmooth 2659 := by
  have ord : orderOf (2:ZMod 2659) = 2658 := by
    apply order_two_of_list (by decide) [2, 3, 443] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2683_checks : AvoidSmooth 2683 := by
  have ord : orderOf (2:ZMod 2683) = 2682 := by
    apply order_two_of_list (by decide) [2, 3, 3, 149] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2719_checks : AvoidSmooth 2719 := by
  have ord : orderOf (2:ZMod 2719) = 1359 := by
    apply order_two_of_list (by decide) [3, 3, 151] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2749_checks : AvoidSmooth 2749 := by
  have ord : orderOf (2:ZMod 2749) = 916 := by
    apply order_two_of_list (by decide) [2, 2, 229] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2797_checks : AvoidSmooth 2797 := by
  have ord : orderOf (2:ZMod 2797) = 2796 := by
    apply order_two_of_list (by decide) [2, 2, 3, 233] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 4000000 in
private theorem successor_2857_checks : AvoidSmooth 2857 := by
  have ord : orderOf (2:ZMod 2857) = 102 := by
    apply order_two_of_list (by decide) [2, 3, 17] (by decide)
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    · reduce_mod_char
    · intro q hq
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
      rcases hq with rfl | rfl | rfl <;> reduce_mod_char <;> decide +kernel
  exact no_smooth_of_checks (by norm_num) (by decide) ord
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (no_mersenne_of_checks (by decide) (by decide +kernel))

private theorem rootGroup0_successor {p : ℕ} (h : p∈rootGroup0) : AvoidSmooth p := by
  simp only [rootGroup0,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_907_checks
  · exact eq.symm ▸ successor_937_checks
  · exact eq.symm ▸ successor_991_checks
  · exact eq.symm ▸ successor_1009_checks
  · exact eq.symm ▸ successor_1021_checks
  · exact eq.symm ▸ successor_1039_checks
  · exact eq.symm ▸ successor_1051_checks
  · exact eq.symm ▸ successor_1171_checks

private theorem rootGroup1_successor {p : ℕ} (h : p∈rootGroup1) : AvoidSmooth p := by
  simp only [rootGroup1,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_1213_checks
  · exact eq.symm ▸ successor_1231_checks
  · exact eq.symm ▸ successor_1279_checks
  · exact eq.symm ▸ successor_1303_checks
  · exact eq.symm ▸ successor_1459_checks
  · exact eq.symm ▸ successor_1489_checks
  · exact eq.symm ▸ successor_1579_checks
  · exact eq.symm ▸ successor_1609_checks

private theorem rootGroup2_successor {p : ℕ} (h : p∈rootGroup2) : AvoidSmooth p := by
  simp only [rootGroup2,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_1657_checks
  · exact eq.symm ▸ successor_1741_checks
  · exact eq.symm ▸ successor_1747_checks
  · exact eq.symm ▸ successor_1759_checks
  · exact eq.symm ▸ successor_1831_checks
  · exact eq.symm ▸ successor_1861_checks
  · exact eq.symm ▸ successor_1933_checks
  · exact eq.symm ▸ successor_1993_checks

private theorem rootGroup3_successor {p : ℕ} (h : p∈rootGroup3) : AvoidSmooth p := by
  simp only [rootGroup3,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_1999_checks
  · exact eq.symm ▸ successor_2011_checks
  · exact eq.symm ▸ successor_2053_checks
  · exact eq.symm ▸ successor_2113_checks
  · exact eq.symm ▸ successor_2131_checks
  · exact eq.symm ▸ successor_2137_checks
  · exact eq.symm ▸ successor_2161_checks
  · exact eq.symm ▸ successor_2179_checks

private theorem rootGroup4_successor {p : ℕ} (h : p∈rootGroup4) : AvoidSmooth p := by
  simp only [rootGroup4,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_2239_checks
  · exact eq.symm ▸ successor_2251_checks
  · exact eq.symm ▸ successor_2269_checks
  · exact eq.symm ▸ successor_2281_checks
  · exact eq.symm ▸ successor_2293_checks
  · exact eq.symm ▸ successor_2371_checks
  · exact eq.symm ▸ successor_2377_checks
  · exact eq.symm ▸ successor_2389_checks

private theorem rootGroup5_successor {p : ℕ} (h : p∈rootGroup5) : AvoidSmooth p := by
  simp only [rootGroup5,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_2473_checks
  · exact eq.symm ▸ successor_2503_checks
  · exact eq.symm ▸ successor_2521_checks
  · exact eq.symm ▸ successor_2539_checks
  · exact eq.symm ▸ successor_2551_checks
  · exact eq.symm ▸ successor_2557_checks
  · exact eq.symm ▸ successor_2617_checks
  · exact eq.symm ▸ successor_2659_checks

private theorem rootGroup6_successor {p : ℕ} (h : p∈rootGroup6) : AvoidSmooth p := by
  simp only [rootGroup6,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with eq | eq | eq | eq | eq
  · exact eq.symm ▸ successor_2683_checks
  · exact eq.symm ▸ successor_2719_checks
  · exact eq.symm ▸ successor_2749_checks
  · exact eq.symm ▸ successor_2797_checks
  · exact eq.symm ▸ successor_2857_checks

private theorem successors_covered : ∀ p∈remainingExponents, AvoidSmooth p := by
  intro p h
  have split : remainingExponents = rootGroup0 ++ rootGroup1 ++ rootGroup2 ++ rootGroup3 ++ rootGroup4 ++ rootGroup5 ++ rootGroup6 := by decide +kernel
  rw [split] at h
  simp only [List.mem_append,or_assoc] at h
  rcases h with h | h | h | h | h | h | h
  · exact rootGroup0_successor h
  · exact rootGroup1_successor h
  · exact rootGroup2_successor h
  · exact rootGroup3_successor h
  · exact rootGroup4_successor h
  · exact rootGroup5_successor h
  · exact rootGroup6_successor h

/-- Every remaining base passes the cofactor and successor checks. -/
def H1 : Prop := ∀ p∈remainingExponents, RootChecks p ∧ AvoidSmooth p

theorem check_all : H1 :=
  fun p hp => ⟨roots_covered p hp,successors_covered p hp⟩

/-- The uniform bound assuming the four core primes and an eight-prime support. -/
def H2 : Prop := bounded (fun n p => p∈remainingExponents ∧ rootSupport p n ∧
  coreSupport p n ∧ 8 ≤ n.primeFactors.card)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1.H1 := by
  change H1 → H2 → bounded (fun n p => p∈remainingExponents ∧
    (p∈reinforcedExponents → coreSupport p n))
  rintro checks ⟨A, hA⟩
  refine ⟨max A 2,?_⟩
  rintro n perfect onlyFive ⟨p,k,hp,hlo,hmod,hk,eq,listed,_extra⟩ evenA avoid
  by_cases little : padicValNat 2 n ≤ 2
  · exact little.trans (le_max_right A 2)
  have odd : Odd (n.factorization 5) := eq ▸ (hp.odd_of_ne_two (by omega)).pow
  have divides : p ∣ n.factorization 5 := eq ▸ dvd_pow_self p hk.ne'
  have roots : rootSupport p n :=
    two_forced_primes hp (by omega) (checks p listed).1 perfect onlyFive odd divides
  have support := four_simple hp (by omega) roots (checks p listed).2 perfect onlyFive odd divides
  exact (hA n perfect onlyFive
    ⟨p,k,hp,hlo,hmod,hk,eq,listed,roots,support.1,support.2 evenA (by omega)⟩ evenA avoid).trans
      (le_max_left A 2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H1_R1_H2_R1_H1_R1
