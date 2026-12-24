import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# The final numerical bounds for the asymmetric split

A large class in the smaller set contradicts the unit count, with three
exceptions. The reversed estimate in the larger set handles these directly.
-/

namespace RatioBound

private lemma large {p q r t E F : ℕ} (ht : 0<t) (pq : 0<q) (pr : r<p)
    (low : (r-1)^2*t ≤ r^2*E)
    (unit : (p-1)*(q-1)*(r-1)*t^2 ≤ p*q*r*F) (up : E^2+F≤t^2)
    (a b : ℕ) (ha : a≤r) (hb : b≤q) (ap : 0<a) (bp : 0<b)
    (bad : b*a^4 < b*(a-1)^4+a^2*(a-1)^2*(b-1)) : False := by
  have xa : (a-1)*r≤a*(r-1) := by
    have := Nat.sub_add_cancel ap
    have := Nat.sub_add_cancel (ap.trans_le ha)
    nlinarith
  have xp : (a-1)*p≤a*(p-1) := by
    nlinarith [Nat.sub_add_cancel ap,Nat.sub_add_cancel (ap.trans_le (ha.trans pr.le))]
  have xb : (b-1)*q≤b*(q-1) := by
    nlinarith [Nat.sub_add_cancel bp,Nat.sub_add_cancel pq]
  have h : (a-1)^2*t≤a^2*E := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (ap.trans_le ha) 2)
    calc
      _ = ((a-1)*r)^2*t := by ring
      _ ≤ (a*(r-1))^2*t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xa 2)
      _ = a^2*((r-1)^2*t) := by ring
      _ ≤ a^2*(r^2*E) := Nat.mul_le_mul_left _ low
      _ = _ := by ring
  have g : (a-1)^2*(b-1)*t^2≤a^2*b*F := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.mul_pos ((ap.trans_le ha).trans_le pr.le) pq) (ap.trans_le ha))
    calc
      _ = ((a-1)*p)*((b-1)*q)*((a-1)*r)*t^2 := by ring
      _ ≤ (a*(p-1))*(b*(q-1))*(a*(r-1))*t^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul xp xb) xa)
      _ = a^2*b*((p-1)*(q-1)*(r-1)*t^2) := by ring
      _ ≤ a^2*b*(p*q*r*F) := Nat.mul_le_mul_left _ unit
      _ = _ := by ring
  apply (Nat.mul_lt_mul_of_pos_right bad (pow_pos ht 2)).not_ge
  calc
    _ = b*((a-1)^2*t)^2+a^2*((a-1)^2*(b-1)*t^2) := by ring
    _ ≤ b*(a^2*E)^2+a^2*(a^2*b*F) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)) (Nat.mul_le_mul_left _ g)
    _ = b*a^4*(E^2+F) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ up

private lemma few {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (qr : q<r) (low : q*(r-1)<p) (up : p<q*r)
    (le : r<11) (sm : r<7 ∨ q<3) :
    (q=2 ∧ r=3 ∧ p=5) ∨ (q=2 ∧ r=7 ∧ p=13) ∨ (q=3 ∧ r=5 ∧ p=13) := by
  have q2 := hq.two_le
  have r3 : 3≤r := by omega
  have rlist : r=3 ∨ r=5 ∨ r=7 := by
    interval_cases r <;> first | omega | exact absurd hr (by decide)
  rcases rlist with rfl|rfl|rfl
  · have eq : q=2 := by omega
    subst q
    omega
  · have ql : q=2 ∨ q=3 := by
      by_contra h
      have eq : q=4 := by omega
      exact (by decide : ¬Nat.Prime 4) (eq ▸ hq)
    rcases ql with rfl|rfl
    · have eq : p=9 := by omega
      exact absurd (eq ▸ hp : Nat.Prime 9) (by decide)
    · have np : p≠14 := by rintro rfl; exact absurd hp (by decide)
      omega
  · have eq : q=2 := by omega
    subst q
    omega

set_option maxHeartbeats 850000 in
theorem solve : ∀ N p q r s t : ℕ, p.Prime → q.Prime → r.Prime → q<r → r<p → q*(r-1)<p →
    N=p^3*q^3*r^3 → s=p*q^2*r^2 → t=p^2*q*r →
    p*((p^3).totient*(q*r)^3)≤(p-1)*s^2 →
    (∃ E : ℕ, q*N.totient*p^3 ≤ (q-1)*N*E ∧ E^2+N.totient≤ t^2) →
    ((∀ x : ℕ, x.Prime → x∣(q*r)^3 → x≠p →
      ∃ k a j : ℕ, N=k*x^a ∧ (1+N/p)%k=x^j%k) →
      ∃ E : ℕ, q*N.totient*(q*r)^3 ≤ (q-1)*N*E ∧
        E^2+(p^3).totient*(q*r)^3≤ s^2) → False := by
  intro N p q r s t hp hq hr qr rp near en sz tz bound hit extra
  have pp := hp.pos
  have qp := hq.pos
  have rp0 := hr.pos
  have p1 : 0<p-1 := Nat.sub_pos_of_lt hp.one_lt
  have q1 : 0<q-1 := Nat.sub_pos_of_lt hq.one_lt
  have tp : 0<t := by rw [tz];positivity
  have c := (Nat.coprime_primes hp hq).mpr (qr.trans rp).ne'
  have d := (Nat.coprime_primes hp hr).mpr rp.ne'
  have g := (Nat.coprime_primes hq hr).mpr qr.ne
  have fac : (p^3).totient=p^2*(p-1) := Nat.totient_prime_pow_succ hp 2
  have phi : N.totient=p^2*(p-1)*(q^2*(q-1))*(r^2*(r-1)) := by
    rw [en,Nat.totient_mul ((d.pow _ _).mul_left (g.pow _ _)),Nat.totient_mul (c.pow _ _),
      fac,Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr]
  have small : p<q*r := by
    have le : p ≤ q*r := by
      rw [fac,sz] at bound
      apply Nat.le_of_mul_le_mul_left _ (show 0<(p-1)*p^2*(q*r)^3 by positivity)
      convert bound using 1 <;> ring
    exact le.lt_of_ne (by
      intro eq
      have h := (Nat.prime_dvd_prime_iff_eq hq hp).mp (eq.symm ▸ dvd_mul_right q r)
      exact (qr.trans rp).ne h)
  obtain ⟨E,elo,ehi⟩ := hit
  have lo : (r-1)^2*t ≤ r^2*E := by
    have mid : p^2*(p-1)*(r-1)≤ r*E := by
      rw [phi,en] at elo
      apply Nat.le_of_mul_le_mul_left _ (show 0<(q-1)*p^3*q^3*r^2 by positivity)
      convert elo using 1 <;> ring
    rw [tz]
    calc
      _ = r*(p^2*(q*(r-1))*(r-1)) := by ring
      _ ≤ r*(p^2*(p-1)*(r-1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (by omega)))
      _ ≤ r*(r*E) := Nat.mul_le_mul_left _ mid
      _ = _ := by ring
  have unit : (p-1)*(q-1)*(r-1)*t^2 ≤ p*q*r*N.totient := by
    rw [tz,phi]
    convert Nat.mul_le_mul_left ((p-1)*(q-1)*(r-1)*p^3*q^2*r^2) small.le using 1 <;> ring
  have le : r<11 := by
    by_contra! h
    exact large tp qp rp lo unit ehi 11 2 h hq.two_le (by decide) (by decide) (by decide)
  have sm : r<7 ∨ q<3 := by
    by_contra! h
    exact large tp qp rp lo unit ehi 7 3 h.1 h.2 (by decide) (by decide) (by decide)
  have reverse (u v : ℕ)
      (u0 : (1+N/p)%(p^3*r^3)=q^u%(p^3*r^3))
      (v0 : (1+N/p)%(p^3*q^3)=r^v%(p^3*q^3)) :
      ∃ F : ℕ, q*N.totient*(q*r)^3 ≤ (q-1)*N*F ∧
        F^2+(p^3).totient*(q*r)^3 ≤ s^2 := by
    apply extra
    intro x hx dvd _
    rcases hx.dvd_mul.mp (hx.dvd_of_dvd_pow dvd) with a|a
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hx hq).mp a
      exact ⟨_,3,u,by rw [en,mul_right_comm],u0⟩
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hx hr).mp a
      exact ⟨_,3,v,en,v0⟩
  subst N s
  rcases few hp hq hr qr near small le sm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · obtain ⟨F,L,H⟩ := reverse 540 20 (by decide +kernel) (by decide +kernel)
    rw [phi] at L
    rw [fac] at H
    clear * - L H
    norm_num at L H
    have k : 116≤F := by omega
    have hh := Nat.pow_le_pow_left k 2
    norm_num at hh
    omega
  · obtain ⟨F,L,H⟩ := reverse 76440 468 (by decide +kernel) (by decide +kernel)
    rw [phi] at L
    rw [fac] at H
    clear * - L H
    norm_num at L H
    have k : 2172≤F := by omega
    have hh := Nat.pow_le_pow_left k 2
    norm_num at hh
    omega
  · obtain ⟨F,L,H⟩ := reverse 46800 3276 (by decide +kernel) (by decide +kernel)
    rw [phi] at L
    rw [fac] at H
    clear * - L H
    norm_num at L H
    have k : 2493≤F := by omega
    have hh := Nat.pow_le_pow_left k 2
    norm_num at hh
    omega

end RatioBound

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := RatioBound.solve
