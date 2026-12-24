import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# Lifting congruences to full prime powers

If a power is 1 mod r but not 1 mod r^a, raising it to a suitable r-power
puts it in the last nontrivial layer. Its powers cover this layer by the
binomial expansion, contradicting the excluded multiplier. Apply this
in both directions. The cofactor bound and two small order exclusions
give the numerical bounds on the primes.
-/

namespace CongruenceLift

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

private lemma lift : ∀ (N r s a b : ℕ), r.Prime → s.Prime → r≠s → 2<r → 2≤a →
    N=r^a*s^b → (∀ j : ℕ, (1+N/r)%(r^a) ≠ s^j%(r^a)) →
    (∀ k : ℕ, r ∣ s^k-1 → r^a ∣ s^k-1) ∧ r^a ∣ s^(r-1)-1 := by
  intro N r s a b hr hs ne gt ha eq res
  have : Fact r.Prime := ⟨hr⟩
  have cop := (Nat.coprime_primes hr hs).mpr ne
  have go (k : ℕ) (d : r ∣ s^k-1) : r^a ∣ s^k-1 := by
    by_cases hk : k=0
    · simp [hk]
    have big : 1<s^k := one_lt_pow₀ hs.one_lt hk
    by_contra fail
    have low : 1 ≤ padicValNat r (s^k-1) :=
      (padicValNat_dvd_iff_le (by omega : s^k-1≠0)).mp (by rwa [pow_one])
    have high : padicValNat r (s^k-1)<a := by
      by_contra! h
      exact fail ((padicValNat_dvd_iff_le (by omega : s^k-1≠0)).mpr h)
    let e := a-1-padicValNat r (s^k-1)
    have h := padicValNat.pow_sub_pow (hr.odd_of_ne_two (by omega)) big d
      (hr.coprime_iff_not_dvd.mp (cop.pow_right k)) (pow_ne_zero e hr.ne_zero)
    rw [one_pow,padicValNat.prime_pow,show padicValNat r (s^k-1)+e=a-1 by unfold e; omega] at h
    obtain ⟨j,hj⟩ := reach (M:=s^b) hr ha h (one_lt_pow₀ big (pow_ne_zero e hr.ne_zero))
    have div : N/r = r^(a-1)*s^b := by
      apply Nat.div_eq_of_eq_mul_right hr.pos
      rw [eq,← mul_assoc,← pow_succ',show a-1+1=a by omega]
    apply res (k*r^e*j)
    rw [div,pow_mul,pow_mul]
    exact hj.symm
  refine ⟨go,go _ ?_⟩
  have e := Nat.ModEq.pow_totient cop.symm
  rw [Nat.totient_prime hr] at e
  exact (Nat.modEq_iff_dvd' (show 1 ≤ s^(r-1) by exact pow_pos hs.pos _)).mp e.symm

theorem solve : ∀ (N p q a b : ℕ), p.Prime → q.Prime → p<q → 2<p → 2≤a → 2≤b →
    N=p^a*q^b → q≤p^a → (∀ d : ℕ, ¬ p ∣ q^d+1) →
    (∀ j : ℕ, (1+N/p)%(p^a) ≠ q^j%(p^a)) →
    (∀ j : ℕ, (1+N/q)%(q^b) ≠ p^j%(q^b)) →
    7≤p ∧ 11≤q ∧ ¬ p ∣ q-1 ∧ p^a ∣ q^(p-1)-1 ∧ q^b ∣ p^(q-1)-1 ∧
    (∀ k : ℕ, p ∣ q^k-1 → p^a ∣ q^k-1) ∧ (∀ k : ℕ, q ∣ p^k-1 → q^b ∣ p^k-1) := by
  intro N p q a b hp hq lt gt ha hb eq bound inv lp lq
  obtain ⟨A,u⟩ := lift N p q a b hp hq lt.ne gt ha eq lp
  obtain ⟨B,v⟩ := lift N q p b a hq hp lt.ne' (gt.trans lt) hb (eq.trans (mul_comm _ _)) lq
  have ne : ¬ p ∣ q-1 := by
    intro d
    have d' := A 1 (by rwa [pow_one])
    rw [pow_one] at d'
    have h := Nat.le_of_dvd (by omega : 0<q-1) d'
    omega
  have nz : q%p ≠ 0 := by
    intro e
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero e))
  have no : q%p ≠ 1 := by
    intro e
    apply ne
    apply (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp
    show 1%p=q%p
    rw [e,Nat.mod_eq_of_lt hp.one_lt]
  have no1 : (q%p + 1)%p ≠ 0 := by
    intro h
    apply inv 1
    rw [pow_one,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mod_eq_of_lt hp.one_lt]
    exact h
  have no2 : ((q%p)^2 + 1)%p ≠ 0 := by
    intro h
    apply inv 2
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.pow_mod,← Nat.add_mod]
    exact h
  have p7 : 7≤p := by
    by_contra! h
    have c := Nat.mod_lt q hp.pos
    have l : p=3 ∨ p=5 := by
      have pl : 3≤p := by omega
      interval_cases p <;> first | decide | norm_num at hp
    rcases l with rfl|rfl
    · omega
    · have a' : q%5=2 ∨ q%5=3 := by omega
      rcases a' with H|H <;> rw [H] at no2 <;> norm_num at no2
  have q11 : 11≤q := by
    by_contra! h
    have q8 : 8≤q := by omega
    interval_cases q <;> norm_num at hq
  exact ⟨p7,q11,ne,u,v,A,B⟩

end CongruenceLift


theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := CongruenceLift.solve
