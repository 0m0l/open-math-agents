import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Excluding a single prime cube with two smaller exponents

One set has no unit differences. It lies on three coordinate lines
modulo the radical of the group order. A bipartite crossing estimate
and the additional Fourier divisibility rule out any full complementary
prime power in its size. The remaining possibilities are excluded by
the constraints on uniform populations.
Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
open OMA.S_arxiv_1804_06328

def H1 : Prop :=
  ∀ (N p q r e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^(e+1)*r^(f+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    ∃ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) ∧
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) ∧
    (U A ∨ U B) ∧ (U A ∨ U C) ∧ (U B ∨ U C) ∧
    ((p^3*r^(f+1)).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card)

def H2 : Prop :=
  ∀ (N p q r e f a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    e≤1 → f≤1 → N=p^3*q^(e+1)*r^(f+1) → a*b=q^(e+1)*r^(f+1) →
    ∀ S : Finset (ZMod N), IsPrimitive S → S.card=p*a →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ y : ZMod N, (p^3*r^(f+1)).Coprime y.val → S.card*q^2 ∣ (p^2*b)^2*nu S y) →
    ∀ (i : ZMod p) (j : ZMod r), (∀ x ∈ S, (x.val : ZMod p)=i ∨ (x.val : ZMod r)=j) →
    a≠1 ∧ ¬ q^(e+1)∣a ∧ (a=q → b=q*r → f=0 → p<q)

def H3 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    N=p^3*q^2*r → p<q →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=p*q → T.card=p^2*(q*r) →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) → False

def H4 : Prop :=
  ∀ (N p q r a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^3*q^2*r^2 → a*b=q^2*r^2 → a∣q*r → ¬p∣a → ¬p∣b →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    S.card=p*a → T.card=p^2*b →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    ∀ (i : ZMod p) (j : ZMod q) (k : ZMod r),
    (∀ x ∈ S, ((x.val : ZMod p)=i ∧ (x.val : ZMod q)=j) ∨
      ((x.val : ZMod p)=i ∧ (x.val : ZMod r)=k) ∨
      ((x.val : ZMod q)=j ∧ (x.val : ZMod r)=k)) →
    let A := fun u => (S.filter fun x => (x.val:ZMod p)-i=u).card
    let B := fun v => (S.filter fun x => (x.val:ZMod q)-j=v).card
    let C := fun w => (S.filter fun x => (x.val:ZMod r)-k=w).card
    let U := fun {l : ℕ} (f : ZMod l → ℕ) => ∀ u v, u≠0 → v≠0 → f u=f v
    (∀ u v, u≠0 → v≠0 → A u+A (-u)=A v+A (-v)) →
    (U A ∨ U B) → (U A ∨ U C) → (U B ∨ U C) →
    ((p^3*r^2).totient ∣ 2*(S.filter fun x => (x.val : ZMod p)≠i).card*
      (S.filter fun x => (x.val : ZMod r)≠k).card) → False

open OMA.R_arxiv_1804_06328_R1

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro axes bound mixed square N p q r e f a b _ hp hq hr pq pr qr he hf eq ab pa pb
    S T hd ps _ sc tc z inv pop gain
  obtain ⟨i,j,k,cen,opp,u,v,w,pair⟩ := axes N p q r e f hp hq hr pq pr qr eq S hd.1 ps inv z
  have qco : q.Coprime (p^3*r^(f+1)) :=
    (((Nat.coprime_primes hq hp).mpr pq.symm).pow_right _).mul_right
      (((Nat.coprime_primes hq hr).mpr qr.ne).pow_right _)
  have rco : r.Coprime (p^3*q^(e+1)) :=
    (((Nat.coprime_primes hr hp).mpr pr.symm).pow_right _).mul_right
      (((Nat.coprime_primes hr hq).mpr qr.ne').pow_right _)
  have qg := gain q _ e hq (hq.coprime_iff_not_dvd.mp qco) (eq.trans (mul_right_comm ..))
  have rg := gain r _ f hr (hr.coprime_iff_not_dvd.mp rco) eq
  rw [tc] at qg rg
  obtain ⟨one,nq,smallq⟩ := bound N p q r e f a b hp hq hr pq pr qr.ne he hf eq ab S ps sc inv
    qg i k (by intro x hx;rcases cen x hx with h|h|h;exact .inl h.1;exact .inl h.1;exact .inr h.2)
  obtain ⟨_,nr,smallr⟩ := bound N p r q f e a b hp hr hq pr pq qr.ne' hf he
    (eq.trans (mul_right_comm ..)) (ab.trans (mul_comm ..)) S ps sc inv
    rg i j (by intro x hx;rcases cen x hx with h|h|h;exact .inl h.1;exact .inl h.1;exact .inr h.1)
  obtain ⟨x,y,hx,hy,xy⟩ := Nat.dvd_mul.mp (show a∣q^(e+1)*r^(f+1) from ⟨b,ab.symm⟩)
  obtain ⟨c,hc,rfl⟩ := (Nat.dvd_prime_pow hq).mp hx
  obtain ⟨d,hdr,rfl⟩ := (Nat.dvd_prime_pow hr).mp hy
  have ce : c≤e := by
    by_contra! h
    apply nq
    rw [← xy,show c=e+1 by omega]
    exact dvd_mul_right _ _
  have df : d≤f := by
    by_contra! h
    apply nr
    rw [← xy,show d=f+1 by omega]
    exact dvd_mul_left _ _
  have pos : c+d>0 := by
    by_contra! h
    exact one (by rw [← xy,show c=0 by omega,show d=0 by omega];simp)
  rcases (show e=1 ∧ f=1 ∨ e=1 ∧ f=0 ∨ e=0 ∧ f=1 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have da : a∣q*r := by
      rw [← xy]
      exact Nat.mul_dvd_mul (by simpa using (pow_dvd_pow q ce)) (by simpa using (pow_dvd_pow r df))
    exact square N p q r a b hp hq hr pq pr qr eq ab da pa pb S T hd ps sc tc pop i j k cen opp u v w pair
  · have aq : a=q := by rw [← xy,show c=1 by omega,show d=0 by omega];simp
    have br : b=q*r := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [aq] at ab
      rw [ab];ring
    exact mixed N p q r hp hq hr pq pr qr.ne (by simpa using eq)
      (smallq aq br rfl) S T hd ps (by rw [sc,aq]) (by rw [tc,br]) pop i j k cen u v w
  · have ar : a=r := by rw [← xy,show c=0 by omega,show d=1 by omega];simp
    have bq : b=r*q := by
      apply Nat.eq_of_mul_eq_mul_left hr.pos
      rw [ar] at ab
      rw [ab];ring
    refine mixed N p r q hp hr hq pr pq qr.ne' (by rw [eq];ring)
      (smallr ar bq rfl) S T hd ps (by rw [sc,ar]) (by rw [tc,bq]) pop i k j ?_ v u w.symm
    intro x hx
    rcases cen x hx with h|h|h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h.symm)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1
