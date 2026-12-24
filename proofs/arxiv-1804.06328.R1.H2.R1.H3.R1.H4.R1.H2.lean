import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Both prime divisors are shared

If a prime does not divide one size, its entire power in the order divides
a unit multiplicity. The ratio bounds force this power to equal two, in
which case comparing powers of the other prime gives a contradiction.
-/

namespace BothFactors

private lemma bounds {q s t x y : ℕ} (hq : 3≤q) (ht : 0<t)
    (hy : 0<y) (a : (q-1)*x*t≤q*s) (b : (q-1)*y*s≤q*t) :
    s < 2*t ∧ x ≤ 2 ∧ (2≤x → t<s) := by
  have sm : s < 2*t := by
    by_contra! h
    have e := Nat.mul_le_mul_right s (Nat.le_mul_of_pos_right (q-1) hy)
    have f := Nat.mul_le_mul_left (q-1) h
    nlinarith [Nat.mul_lt_mul_of_pos_right (by omega : q < 2*(q-1)) ht]
  refine ⟨sm,?_,?_⟩
  · by_contra! h
    have e := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (q-1) (show 3 ≤ x by omega))
    have f := Nat.mul_lt_mul_of_pos_left sm (show 0<q by omega)
    nlinarith [Nat.mul_le_mul_right t (show 2*q ≤ 3*(q-1) by omega)]
  · intro h
    have e := Nat.mul_le_mul_right t (Nat.mul_le_mul_left (q-1) h)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
    nlinarith [Nat.mul_lt_mul_of_pos_right (by omega : q < 2*(q-1)) ht]

private lemma factors {p q a b s t x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (lt : p<q) (st : s*t=p^(a+1)*q^(b+1))
    (dx : s ∣ t^2*x) (hx : 0<x) (sm : s<2*t)
    (bound : x≤2) (pos : 2≤x → t<s) : p∣t ∧ q∣t := by
  have force (r i : ℕ) (hr : r.Prime) (rd : r^(i+1) ∣ s*t) (abs : ¬r∣t) :
      r^(i+1)=2 ∧ 2≤x ∧ r^(i+1) ∣ s := by
    have co := (hr.coprime_iff_not_dvd.mpr abs).pow_left (i+1)
    have dv := co.dvd_of_dvd_mul_right rd
    have dvx := (co.pow_right 2).dvd_of_dvd_mul_left (dv.trans dx)
    have lo := Nat.pow_le_pow_right hr.pos (by omega : 1 ≤ i+1)
    rw [pow_one] at lo
    have := Nat.le_of_dvd hx dvx
    have ll := hr.two_le
    exact ⟨by omega,by omega,dv⟩
  constructor
  · by_contra ne
    obtain ⟨e,xx,dv⟩ := force p a hp (st.symm ▸ dvd_mul_right _ _) ne
    rw [e] at st dv
    obtain ⟨w,rfl⟩ := dv
    rw [mul_assoc] at st
    have prod := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) st
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hq).mp (show w∣q^(b+1) from ⟨t,prod.symm⟩)
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hq).mp
      (show t∣q^(b+1) from ⟨w,prod.symm.trans (mul_comm w t)⟩)
    have l := pos xx
    rcases le_or_gt k j with h|h
    · have h' := Nat.pow_le_pow_right hq.pos h
      omega
    · have h' := Nat.pow_le_pow_right hq.pos (show j+1 ≤ k by omega)
      rw [pow_succ,← hj,← hk] at h'
      nlinarith [hq.two_le]
  · by_contra ne
    obtain ⟨e,_,_⟩ := force q b hq (st.symm ▸ dvd_mul_left _ _) ne
    have h := Nat.pow_le_pow_right hq.pos (by omega : 1 ≤ b+1)
    rw [pow_one,e] at h
    have := hp.two_le
    omega

theorem solve : ∀ p q a b s t x y : ℕ, p.Prime → q.Prime → p < q →
    0 < s → 0 < t → s*t=p^(a+1)*q^(b+1) →
    0 < x → 0 < y → s ∣ t^2*x → t ∣ s^2*y →
    (q-1)*x*t ≤ q*s → (q-1)*y*s ≤ q*t →
    0<a ∧ 0<b ∧ p∣s ∧ p∣t ∧ q∣s ∧ q∣t ∧ x≤2 ∧ y≤2 := by
  intro p q a b s t x y hp hq lt hs ht st hx hy dx dy A B
  have q3 : 3≤q := by have := hp.two_le; omega
  obtain ⟨l,x2,fx⟩ := bounds q3 ht hy A B
  obtain ⟨l',y2,fy⟩ := bounds q3 hs hx B A
  obtain ⟨pt,qt⟩ := factors hp hq lt st dx hx l x2 fx
  obtain ⟨ps,qs⟩ := factors hp hq lt ((mul_comm t s).trans st) dy hy l' y2 fy
  refine ⟨?_,?_,ps,pt,qs,qt,x2,y2⟩
  · by_contra! z
    rw [show a=0 by omega,zero_add,pow_one] at st
    have d : p*p ∣ p*q^(b+1) := st ▸ Nat.mul_dvd_mul ps pt
    have f := (Nat.dvd_of_mul_dvd_mul_left hp.pos d)
    exact lt.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow f))
  · by_contra! z
    rw [show b=0 by omega,zero_add,pow_one,mul_comm (p^(a+1))] at st
    have d : q*q ∣ q*p^(a+1) := st ▸ Nat.mul_dvd_mul qs qt
    have f := Nat.dvd_of_mul_dvd_mul_left hq.pos d
    exact lt.ne' ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow f))

end BothFactors

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1.H2 := BothFactors.solve
