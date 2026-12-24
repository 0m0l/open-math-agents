import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Balance for three primes with only one unrestricted exponent

When the complementary factor is cube-free, an extra square in a
divisibility can be cancelled even for unequal sizes. If one set has
no unit differences, count pairs crossing the p-coordinate partition.
Two disjoint classes each require at least phi(N) times the size ratio,
which forces 4 phi(N) at most N. Three distinct prime factors give
the opposite strict inequality. Thus both sizes agree and each unit
occurs exactly once on both sides.
Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma strict {s t x q r : ℕ} (qs : 3≤q) (rs : 5≤r)
    (sp : 0<s) (bd : (q-1)*(r-1)*x*t≤q*r*s) : x*t<2*s := by
  have near : q*r < (q-1)*(r-1)*2 := by
    have i : q = q-1+1 := by omega
    have j : r = r-1+1 := by omega
    rw [i,j]
    simp only [Nat.add_sub_cancel]
    set u := q-1
    set v := r-1
    have hu : 2 ≤ u := by omega
    have hv : 4 ≤ v := by omega
    nlinarith
  rw [mul_assoc] at bd
  have z := bd.trans_lt (Nat.mul_lt_mul_of_pos_right near sp)
  rw [mul_assoc _ 2 s] at z
  exact Nat.lt_of_mul_lt_mul_left z

private lemma small {l u : ℕ} (hl : l.Prime) (d : l^3∣l^2*u) (co : l.Coprime u) :
    False := by
  have h := (co.pow_left 3).dvd_of_dvd_mul_right d
  rw [pow_succ l 2] at h
  have a := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos 2)
    (show l^2*l∣l^2*1 by simpa using h)
  exact hl.not_dvd_one a

def H1 : Prop :=
  ∀ p k m s t x y : ℕ, p.Prime → ¬p∣m → (∀ l : ℕ, l.Prime → ¬l^3∣m) →
    0<s → 0<t → s*t=p^k*m →
    s∣t^2*x → t∣s^2*y → x*t<2*s → y*s<2*t →
    (x=0 → (∀ Y n : ℕ, 0<Y → ¬p∣Y → s*Y^2∣t^2*n → s*Y∣t*n) → False) →
    (y=0 → (∀ Y n : ℕ, 0<Y → ¬p∣Y → t*Y^2∣s^2*n → t*Y∣s*n) → False) →
    s=t ∧ x=1 ∧ y=1

def H2 : Prop :=
  ∀ (N p q r k e f : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    e≤1 → f≤1 → N=p^(k+1)*q^(e+1)*r^(f+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=0 →
    (∀ Y n : ℕ, 0<Y → ¬p∣Y → S.card*Y^2∣T.card^2*n → S.card*Y∣T.card*n) →
    4*N.totient≤N

def H3 : Prop :=
  ∀ p q r k e f N : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    N=p^(k+1)*q^(e+1)*r^(f+1) → N<4*N.totient

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m∣p^d+1) →
    (∀ q m b : ℕ, q.Prime → ¬ q∣m → 2 ≤ b → N=m*q^(b+1) → 2*q ≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card=N → ¬ Nat.Coprime S.card T.card →
      (∀ m a : ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d : ℕ, m∣2^d+1) →
      a=1 ∧ 2∣S.card ∧ 2∣T.card) →
      (∀ y : ZMod N, S.card∣T.card^2 * nu S y ∧ (y ≠ 0 → nu S y<S.card)) →
      (∀ y : ZMod N, T.card∣S.card^2 * nu T y ∧ (y ≠ 0 → nu T y<T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
      N=p^(a+1)*q^(b+1)*r^(c+1) →
      (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
      (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
      (∃ l : ℕ, l.Prime ∧ l∣S.card ∧ l∣T.card ∧ l^3∣N)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
      ∀ r : ℕ, r.Prime → 2<r → r^2∣N →
      (∀ p : ℕ, p.Prime → p∣N → p≠r → ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
      ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
      N=p^(a+1)*q^(b+1)*r^(c+1) →
      (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
      ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
        2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
      (∀ X ∈ [S,T], ∀ p : ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
      ∀ i : ℕ, p∣(X.filter fun x => x.val%p=i).card) →
      (∀ p q r k e f : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
      e≤1 → f≤1 → N=p^(k+1)*q^(e+1)*r^(f+1) →
      S.card=T.card ∧ nu S 1=1 ∧ nu T 1=1) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro trans mixed density rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop _
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop ?_
  intro p q r k i j hp hq hr pq pr qr hi hj eq
  have sorted (u v w e f g : ℕ) (hu : u.Prime) (hv : v.Prime) (hw : w.Prime)
      (uv : u<v) (vw : v<w) (n : N=u^(e+1)*v^(f+1)*w^(g+1)) :
      nu S 1*T.card<2*S.card ∧ nu T 1*S.card<2*T.card ∧
      (∃ l : ℕ, l.Prime ∧ l∣S.card ∧ l∣T.card ∧ l^3∣S.card*T.card) := by
    have vv : 3≤v := by have := hu.two_le; omega
    have ww : 5≤w := by
      by_contra! h
      rw [show w=4 by omega] at hw
      exact (by decide : ¬ Nat.Prime 4) hw
    obtain ⟨le,ge,cube⟩ := cases u v w e f g hu hv hw uv vw n
    rw [card]
    exact ⟨strict vv ww hd.1.card_pos le,strict vv ww hd.2.1.card_pos ge,cube⟩
  have c : nu S 1*T.card<2*S.card ∧ nu T 1*S.card<2*T.card ∧
      (∃ l : ℕ, l.Prime ∧ l∣S.card ∧ l∣T.card ∧ l^3∣S.card*T.card) := by
    rcases lt_or_gt_of_ne pq with h|h
    · exact sorted p q r k i j hp hq hr h qr eq
    rcases lt_or_gt_of_ne pr with u|u
    · exact sorted q p r i k j hq hp hr h u (by rw [eq,mul_comm (p^(k+1))])
    · exact sorted q r p i j k hq hr hp qr u (by rw [eq];ring)
  have qc := (Nat.coprime_primes hq hr).mpr qr.ne
  have free (l : ℕ) (hl : l.Prime) (d : l^3∣q^(i+1)*r^(j+1)) : False := by
    have z : l^3∣q^2*r^2 :=
      d.trans (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (pow_dvd_pow _ (by omega)))
    rcases hl.dvd_mul.mp ((dvd_pow_self _ (by decide : 3 ≠ 0)).trans z) with h|h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow h)
      exact small hl z (qc.pow_right 2)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hr).mp (hl.dvd_of_dvd_pow h)
      rw [mul_comm] at z
      exact small hl z (qc.symm.pow_right 2)
  have co : p.Coprime (q^(i+1)*r^(j+1)) :=
    (((Nat.coprime_primes hp hq).mpr pq).pow_right _).mul_right
      (((Nat.coprime_primes hp hr).mpr pr).pow_right _)
  have hiN := density p q r k i j N hp hq hr pq pr qr eq
  apply trans p (k+1) _ _ _ _ _ hp (hp.coprime_iff_not_dvd.mp co) free
    hd.1.card_pos hd.2.1.card_pos (by rw [card,eq,mul_assoc]) (ds 1).1 (dt 1).1 c.1 c.2.1
  · intro os h
    exact hiN.not_ge (mixed N p q r k i j hp hq hr pq pr qr hi hj eq S T hd ps us os h)
  · intro ot h
    exact hiN.not_ge (mixed N p q r k i j hp hq hr pq pr qr hi hj eq T S
      (isFormallyDual_symm hd) pt ut ot h)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
