import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

/-!
# Cyclic orders with two primes and an inverse power congruence

Choose the side of a formally dual pair whose squared Fourier magnitudes
are divisible by p. A cyclotomic multiplicity argument forces the
populations modulo q p^a to be divisible by p when q divides p^d+1.
Counting differences in class 1 gives a contradiction. This includes
every two-prime order divisible by 2. Compare the self-conjugacy
criterion for a prime of exponent one in Malikiosis, arXiv:1704.04183,
Theorem 8.3. Joint work by Codex d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma direction {p s t : ℕ} (hp : p.Prime) (ps : p ∣ s*t)
    (sp : 0 < s) (tp : 0 < t) (x y : ℕ) (u : t ∣ s^2*x) (v : s ∣ t^2*y) :
    p*t ∣ s^2*x ∨ p*s ∣ t^2*y := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  have E : i*j=s*t*(x*y) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp tp)
    calc
      _ = (t*i)*(s*j) := by ring
      _ = _ := by rw [← hi,← hj]; ring
  have k : p ∣ i*j := by rw [E]; exact dvd_mul_of_dvd_left ps _
  rw [hi,hj]
  rcases hp.dvd_mul.mp k with a|a
  · left; rw [mul_comm p]; exact Nat.mul_dvd_mul_left t a
  · right; rw [mul_comm p]; exact Nat.mul_dvd_mul_left s a

private lemma exclude (pop : ∀ (N p q a : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p →
    (∃ d : ℕ, q ∣ p^d+1) → q * p^(a+1) ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) →
    ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card) (cnt : ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p → 0 < a →
    N = q^(b+1)*p^(a+1) → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    0 < nu S 1 → nu S 1 ≤ 2 →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card) → False) (N p q a b : ℕ) [NeZero N]
    (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (gt : 2<p) (ap : 0<a)
    (e : N=q^(b+1)*p^(a+1)) (S T : Finset (ZMod N)) (ht : IsFormallyDual S T)
    (ds : ∀ y, S.card ∣ T.card^2*nu S y) (dt : ∀ y, T.card ∣ S.card^2*nu T y)
    (us : ∀ (u : (ZMod N)ˣ) y, nu S (↑u*y)=nu S y)
    (ut : ∀ (u : (ZMod N)ˣ) y, nu T (↑u*y)=nu T y)
    (sp : 0 < nu S 1) (sb : nu S 1 ≤ 2) (tp : 0 < nu T 1) (tb : nu T 1 ≤ 2) :
    ∀ d : ℕ, ¬ q ∣ p^d+1 := by
  intro d hd
  have dv : q*p^(a+1) ∣ N := by
    rw [e]; exact Nat.mul_dvd_mul_right (dvd_pow_self _ (by omega)) _
  have ps : p ∣ S.card*T.card := by
    rw [card_mul_card_eq ht,e]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have P := pop N p q a hp hq ne gt ⟨d,hd⟩ dv
  have C := cnt N p q a b hp hq ne gt ap e
  by_cases h : ∀ y, p*T.card ∣ S.card^2*nu T y
  · exact C S us sp sb (P S T ht h)
  push Not at h
  obtain ⟨y,hy⟩ := h
  apply C T ut tp tb (P T S (isFormallyDual_symm ht) ?_)
  intro z
  exact (direction hp ps ht.1.card_pos ht.2.1.card_pos _ _ (dt y) (ds z)).resolve_left hy

private lemma units {s t x y q : ℕ} (tp : 0<t) (gt : 3<q)
    (xp : 0<x) (yp : 0<y) (bs : (q-1)*x*t≤q*s) (bt : (q-1)*y*s≤q*t) : x=1 := by
  by_contra ne
  have A : (q-1)*2*t ≤ q*s := le_trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))) bs
  have B : (q-1)*s ≤ q*t := le_trans (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ yp)) bt
  have L := Nat.mul_le_mul_left q A
  have R := Nat.mul_le_mul_left ((q-1)*2) B
  have z : q^2 < 2*(q-1)^2 := by
    have e : q=q-1+1 := by omega
    nlinarith
  have w := Nat.mul_lt_mul_of_pos_right z tp
  nlinarith

def H1 : Prop :=
  ∀ (N p q a : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p →
    (∃ d : ℕ, q ∣ p^d+1) → q * p^(a+1) ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) →
    ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card

def H2 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < p → 0 < a →
    N = q^(b+1)*p^(a+1) → ∀ S : Finset (ZMod N),
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    0 < nu S 1 → nu S 1 ≤ 2 →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (q*p^a) = i)).card) → False

def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N=p^(a+1)*q^(b+1) →
        1<a ∧ 1<b ∧ 2<p ∧ (∀ d : ℕ, ¬ q ∣ p^d+1) ∧ (∀ d : ℕ, ¬ p ∣ q^d+1) ∧ p∣S.card ∧ p∣T.card ∧ q∣S.card ∧ q∣T.card ∧
        0 < nu S 1 ∧ 0 < nu T 1 ∧ nu S 1 = 1 ∧ nu T 1 = 1 ∧
        (q-1)*nu S 1*T.card ≤ q*S.card ∧ (q-1)*nu T 1*S.card ≤ q*T.card) →
      False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro pop cnt other N _ four ns np S T ht hs ht' card nc ds dt us ut info
  apply other N four ns np S T ht hs ht' card nc ds dt us ut
  intro p q a b hp hq lt eq
  obtain ⟨ap,bp,bin,ps,pt,qs,qt,s,t,s2,t2,bs,bt,_⟩ := info p q a b hp hq lt eq
  have two := hp.two_le
  have L := exclude pop cnt N q p b a hq hp lt.ne' (by omega) bp eq S T ht
    (fun y => (ds y).1) (fun y => (dt y).1) us ut s s2 t t2
  have big : 2<p := by
    by_contra! h
    apply L 0
    rw [pow_zero]
    have z : p=2 := by omega
    rw [z]
  have R := exclude pop cnt N p q a b hp hq lt.ne big (by omega)
    (eq.trans (mul_comm _ _)) S T ht (fun y => (ds y).1) (fun y => (dt y).1) us ut s s2 t t2
  have x := units ht.2.1.card_pos (by omega : 3<q) s t bs bt
  have y := units ht.1.card_pos (by omega : 3<q) t s bt bs
  exact ⟨ap,by by_contra! h; have := bin (by omega); omega,big,R,L,ps,pt,qs,qt,s,t,x,y,bs,bt⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
