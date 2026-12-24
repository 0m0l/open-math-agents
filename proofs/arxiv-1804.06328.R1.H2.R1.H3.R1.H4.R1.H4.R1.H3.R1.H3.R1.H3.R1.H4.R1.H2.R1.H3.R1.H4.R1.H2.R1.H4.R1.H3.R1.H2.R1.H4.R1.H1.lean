import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# Lifting on two complementary prime powers

At a prime r with exponent c, first raise to the complementary totient.
The valuation at r is unchanged. Raise by a suitable power of r and
combine the two prime-power congruences via the Chinese remainder theorem.
-/

namespace TripleLift

private lemma firstOrder {r a x : ℕ} (ha : 2≤a) (d : r^(a-1) ∣ x)
    (j : ℕ) : (1+x)^j ≡ 1+x*j [MOD r^a] := by
  have v : r^a ∣ x*x := by
    refine dvd_trans ?_ (Nat.mul_dvd_mul d d)
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  have E : (x:ZMod (r^a))*(x:ZMod (r^a))=0 := by
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr v
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    linear_combination (j:ZMod (r^a)) * E

private lemma reach {r a v M : ℕ} (hr : r.Prime) (ha : 2≤a)
    (eq : padicValNat r (v-1)=a-1) (gt : 1<v) :
    ∃ j : ℕ, v^j ≡ 1+r^(a-1)*M [MOD r^a] := by
  have : Fact r.Prime := ⟨hr⟩
  have d : r^(a-1) ∣ v-1 := eq ▸ pow_padicValNat_dvd (p:=r) (n:=v-1)
  obtain ⟨u,hu⟩ := d
  have nd : ¬r∣u := by
    intro w
    have ne := pow_succ_padicValNat_not_dvd (p:=r) (show v-1≠0 by omega)
    rw [eq,pow_succ,hu] at ne
    exact ne (Nat.mul_dvd_mul_left _ w)
  have : NeZero r := ⟨hr.ne_zero⟩
  have unit := (ZMod.isUnit_iff_coprime u r).mpr (hr.coprime_iff_not_dvd.mpr nd).symm
  let j := ((u:ZMod r)⁻¹*M).val
  have h : u*j ≡ M [MOD r] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    unfold j
    rw [Nat.cast_mul,ZMod.natCast_zmod_val,← mul_assoc,ZMod.mul_inv_of_unit _ unit,one_mul]
  refine ⟨j,?_⟩
  have step := firstOrder (x:=v-1) (r:=r) ha ⟨u,hu⟩ j
  rw [show 1+(v-1)=v by omega,hu,mul_assoc] at step
  apply step.trans
  have lift := (h.mul_left' (r^(a-1))).add_left 1
  rwa [← pow_succ,show a-1+1=a by omega] at lift

private lemma component {p q r a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) (gt : 2<r) (hc : 2≤c)
    (nd : ¬r∣q-1) (fail : ¬r^c∣p^(r-1)-1) :
    ∃ j : ℕ, (1+(r^c*q^b*p^a)/r) ≡ p^j [MOD r^c*q^b] := by
  have : Fact r.Prime := ⟨hr⟩
  have cop := (Nat.coprime_primes hr hp).mpr pr.symm
  have big : 1<p^(r-1) := one_lt_pow₀ hp.one_lt (by omega)
  have d : r ∣ p^(r-1)-1 := by
    have e := Nat.ModEq.pow_totient cop.symm
    rw [Nat.totient_prime hr] at e
    exact (Nat.modEq_iff_dvd' big.le).mp e.symm
  have low : 1 ≤ padicValNat r (p^(r-1)-1) :=
    (padicValNat_dvd_iff_le (by omega : p^(r-1)-1≠0)).mp (by rwa [pow_one])
  have high : padicValNat r (p^(r-1)-1)<c := by
    by_contra! h
    exact fail ((padicValNat_dvd_iff_le (by omega : p^(r-1)-1≠0)).mpr h)
  let e := c-1-padicValNat r (p^(r-1)-1)
  let t := (q^b).totient
  have tp : 0<t := Nat.totient_pos.mpr (pow_pos hq.pos _)
  have tn : ¬r ∣ t := by
    by_cases zero : b=0
    · simp [t,zero,hr.ne_one]
    rw [show t=q^(b-1)*(q-1) from Nat.totient_prime_pow hq (by omega),hr.dvd_mul]
    exact fun h => qr.symm ((Nat.prime_dvd_prime_iff_eq hr hq).mp
      (hr.dvd_of_dvd_pow (h.resolve_right nd)))
  have exp := Nat.mul_ne_zero (pow_ne_zero e hr.ne_zero) tp.ne'
  have h := padicValNat.pow_sub_pow (hr.odd_of_ne_two (by omega)) big d
    (hr.coprime_iff_not_dvd.mp (cop.pow_right _)) exp
  rw [one_pow,padicValNat.mul (pow_ne_zero e hr.ne_zero) tp.ne',padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd tn,add_zero,show padicValNat r (p^(r-1)-1)+e=c-1 by unfold e; omega] at h
  obtain ⟨j,hj⟩ := reach (M:=q^b*p^a) hr hc h (one_lt_pow₀ big exp)
  have div : r^c*q^b*p^a/r = r^(c-1)*(q^b*p^a) := by
    apply Nat.div_eq_of_eq_mul_right hr.pos
    rw [← mul_assoc,← pow_succ',show c-1+1=c by omega,mul_assoc]
  refine ⟨(r-1)*(r^e*t)*j,?_⟩
  rw [div]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (((Nat.coprime_primes hr hq).mpr qr.symm).pow_left c |>.pow_right b)).mp
  refine ⟨by rw [pow_mul,pow_mul]; exact hj.symm, ?_⟩
  have ht : p^t ≡ 1 [MOD q^b] :=
    Nat.ModEq.pow_totient (((Nat.coprime_primes hp hq).mpr pq).pow_right _)
  have hh : r^(c-1)*(q^b*p^a) ≡ 0 [MOD q^b] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h1 := hh.add_left 1
  rw [add_zero] at h1
  rw [show (r-1)*(r^e*t)*j=t*((r-1)*r^e*j) by ring,pow_mul]
  exact h1.trans (by simpa using (ht.pow ((r-1)*r^e*j)).symm)

theorem solve : ∀ N p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    2<r → 2≤c → N=p^a*q^b*r^c → ¬r∣p-1 → ¬r∣q-1 →
    ¬r^c∣p^(r-1)-1 → ¬r^c∣q^(r-1)-1 →
    ∀ x : ℕ, x.Prime → x∣N → x≠r → ∃ k l j : ℕ, N=k*x^l ∧ (1+N/r)%k=x^j%k := by
  intro N p q r a b c hp hq hr pq pr qr gt hc eq np nq fp fq x hx d ne
  rw [eq,hx.dvd_mul,hx.dvd_mul] at d
  rcases d with (u|u)|u
  · have := (Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow u)
    subst x
    obtain ⟨j,hj⟩ := component (a:=a) (b:=b) hp hq hr pq pr qr gt hc nq fp
    have f : N=r^c*q^b*p^a := by rw [eq]; ring
    exact ⟨_,_,j,f,by rw [f];exact hj⟩
  · have := (Nat.prime_dvd_prime_iff_eq hx hq).mp (hx.dvd_of_dvd_pow u)
    subst x
    obtain ⟨j,hj⟩ := component (a:=b) (b:=a) hq hp hr pq.symm qr pr gt hc np fq
    have f : N=r^c*p^a*q^b := by rw [eq]; ring
    exact ⟨_,_,j,f,by rw [f];exact hj⟩
  · exact (ne ((Nat.prime_dvd_prime_iff_eq hx hr).mp (hx.dvd_of_dvd_pow u))).elim

end TripleLift

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1.H1 := TripleLift.solve
