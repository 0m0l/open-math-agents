import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# The asymmetric size split for three prime cubes

Retain the exact squared Fourier magnitude at the units in the multiplier and the filtered energy estimates. In the indicated factorization the larger prime forces one set to have a large class, except at three small triples. There the other set has an impossible class instead. Joint work by Codex 4e1cd5b1 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N r C : ℕ) [NeZero N], r.Prime → 2<r → r^2∣N →
    (∀ p : ℕ, p.Prime → p∣C → p≠r →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card^2=C*T.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    ∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x

def H2 : Prop :=
  ∀ (N l p C M : ℕ) [NeZero N], l.Prime → l ∣ M → M ∣ N → p.Prime → p ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card^2=C*T.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    nu S 1=1 → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∃ B : ℕ, l*B≤(l-1)*S.card^2 ∧ M.totient≤B ∧ (C.Coprime M → M.totient*C≤B) ∧
    ((∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
      ∃ E : ℕ, p*N.totient*C ≤ (p-1)*N*E ∧ E^2+B≤S.card^2)

def H3 : Prop :=
  ∀ N p q r s t : ℕ, p.Prime → q.Prime → r.Prime → q<r → r<p → q*(r-1)<p →
    N=p^3*q^3*r^3 → s=p*q^2*r^2 → t=p^2*q*r →
    p*((p^3).totient*(q*r)^3)≤(p-1)*s^2 →
    (∃ E : ℕ, q*N.totient*p^3 ≤ (q-1)*N*E ∧ E^2+N.totient≤ t^2) →
    ((∀ x : ℕ, x.Prime → x∣(q*r)^3 → x≠p →
      ∃ k a j : ℕ, N=k*x^a ∧ (1+N/p)%k=x^j%k) →
      ∃ E : ℕ, q*N.totient*(q*r)^3 ≤ (q-1)*N*E ∧
        E^2+(p^3).totient*(q*r)^3≤ s^2) → False

def H4 : Prop :=
  ∀ (N:ℕ) [NeZero N], N≠4→¬ Squarefree N→
    (∀ p m:ℕ, p.Prime→N≠p^(m+1))→
    (∀ p m a:ℕ, p.Prime→¬ p∣m→2<p→N=m*p^(a+1)→∀ d:ℕ, ¬ m∣p^d+1)→
    (∀ q m b:ℕ, q.Prime→¬ q∣m→2≤b→N=m*q^(b+1)→2*q≤ m)→
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T→IsPrimitive S→IsPrimitive T→
  S.card*T.card=N→¬ Nat.Coprime S.card T.card→
  (∀ m a:ℕ, (¬ 2∣m)→N=m*2^(a+1)→(∃ d:ℕ, m∣2^d+1)→
  a=1∧2∣S.card∧2∣T.card)→
  (∀ y : ZMod N, S.card∣T.card^2*nu S y∧(y≠0→ nu S y<S.card))→
  (∀ y : ZMod N, T.card∣S.card^2*nu T y∧(y≠0→ nu T y<T.card))→
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y)→
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y)→
  (∀ p q a b:ℕ, p.Prime→ q.Prime→ p<q→N≠p^(a+1)*q^(b+1))→
  (∀ p q r a b c:ℕ, p.Prime→ q.Prime→ r.Prime→ p<q→ q < r→
  N=p^(a+1)*q^(b+1)*r^(c+1)→
  (q-1)*(r-1)*nu S 1*T.card≤q*r*S.card ∧
  (q-1)*(r-1)*nu T 1*S.card≤q*r*T.card ∧
  (∃ l:ℕ, l.Prime∧l∣S.card∧l∣T.card∧l^3∣N))→
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime→2<p→ p^2∣N→ p∣X.card→
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card)→
  (∀ p q r k e f:ℕ, p.Prime→ q.Prime→ r.Prime→ p≠q→ p≠r→ q<r→
    e≤1→ f≤1→N≠p^(k+1)*q^(e+1)*r^(f+1))→
  (∀ s t:ℕ, (s=S.card∧t=T.card)∨(s=T.card∧t=S.card)→
    ∀ (q r E k D H:ℕ), q.Prime→ r.Prime→ q∣N→ r∣N→1<E→E∣(q*r)^k→
      E∣t→E.Coprime s→ s.gcd (t^2)=D*H^2→Squarefree D→E*N.totient<H*N)→
  (∀ p q r l i j k m:ℕ, p.Prime→ q.Prime→ r.Prime→ l.Prime→
    p<q→ q<r→ r < l→ i≤1→ j≤1→ k≤1→ m≤1→
    N≠p^(i+1)*q^(j+1)*r^(k+1)*l^(m+1))→
  (∀ p q r e:ℕ, p.Prime→ q.Prime→ r.Prime→ p≠q→ p≠r→ q≠r→
    1≤e→ e≤2→N≠p^3*q^3*r^e)→
  (∀ p q r:ℕ, p.Prime→ q.Prime→ r.Prime→ q<r→ r<p→ q*(r-1)<p→ N=p^3*q^3*r^3→
   ∀ X Y:Finset (ZMod N), (X=S∧Y=T)∨(X=T∧Y=S)→
   X.card=p*q^2*r^2→ Y.card=p^2*q*r→ nu X 1=1→ nu Y 1=1→False)→False

open Finset
set_option maxHeartbeats 650000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro focus energy numeric rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases _phase pop triple limit missing4 cubes
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases pop
    triple limit missing4 cubes ?_
  intro p q r hp hq hr qr rp near en X Y which sx ty oneX oneY
  have data : IsFormallyDual X Y ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y) ∧
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu Y (↑u*y)=nu Y y) := by
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hd,us,ut⟩
    · exact ⟨isFormallyDual_symm hd,ut,us⟩
  obtain ⟨dual,ix,iy⟩ := data
  have ux (u : (ZMod N)ˣ) : nu X u=1 := by simpa using (ix u 1).trans oneX
  have uy (u : (ZMod N)ˣ) : nu Y u=1 := by simpa using (iy u 1).trans oneY
  have p3 : p^3∣N := ⟨q^3*r^3,by rw [en,mul_assoc]⟩
  have p2 : p^2∣N := (pow_dvd_pow p (by decide : 2≤3)).trans p3
  have pd : p∣p^3 := dvd_pow_self p (by decide)
  have qn : q∣N := by
    rw [en]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) _
  have xeq : X.card^2=(q*r)^3*Y.card := by rw [sx,ty];ring
  have yeq : Y.card^2=p^3*X.card := by rw [sx,ty];ring
  have co : ((q*r)^3).Coprime (p^3) :=
    ((((Nat.coprime_primes hq hp).mpr (qr.trans rp).ne).mul_left
      ((Nat.coprime_primes hr hp).mpr rp.ne)).pow_left 3).pow_right 3
  obtain ⟨A,upper,_,lower,ef⟩ := energy N p q ((q*r)^3) (p^3) hp pd p3 hq qn X Y dual xeq ix oneX uy
  obtain ⟨B,_,base,_,eg⟩ := energy N p q (p^3) N hp (pd.trans p3) (dvd_refl N) hq qn Y X
    (isFormallyDual_symm dual) yeq iy oneY ux
  have gt := lt_of_le_of_lt hr.two_le rp
  refine numeric N p q r X.card Y.card hp hq hr qr rp near en sx ty
    ((Nat.mul_le_mul_left p (lower co)).trans upper) ?_ ?_
  · have g := focus N p (p^3) hp gt p2 (fun x hx d ne =>
      False.elim (ne ((Nat.prime_dvd_prime_iff_eq hx hp).mp (hx.dvd_of_dvd_pow d))))
      Y X (isFormallyDual_symm dual) yeq ix oneX
    obtain ⟨E,h,k⟩ := eg g
    exact ⟨E,h,(Nat.add_le_add_left base _).trans k⟩
  · intro test
    obtain ⟨E,h,k⟩ := ef (focus N p ((q*r)^3) hp gt p2 test X Y dual xeq iy oneY)
    exact ⟨E,h,(Nat.add_le_add_left (lower co) _).trans k⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
