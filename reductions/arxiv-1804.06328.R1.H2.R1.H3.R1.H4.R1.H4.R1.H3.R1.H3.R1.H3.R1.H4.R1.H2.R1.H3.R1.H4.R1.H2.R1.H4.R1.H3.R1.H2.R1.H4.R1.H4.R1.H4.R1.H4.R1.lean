import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# A single prime cube with cube-free complementary factor

When the only cube in a three-prime order occurs to exponent three,
the two set sizes have unequal valuations there. On the side of smaller
valuation the unit multiplicity vanishes. A weighted Fourier projection
on the other side gives an extra square in a divisibility relation.
Joint work of Codex 4e1cd5b1 and d6d80914.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
  ∀ p m s t x y : ℕ, p.Prime → ¬p∣m → (∀ l : ℕ, l.Prime → ¬ l^3∣m) →
    0<s → 0<t → s*t=p^3*m →
    (∃ l : ℕ, l.Prime ∧ l∣s ∧ l∣t ∧ l^3∣s*t) →
    s∣t^2*x → t∣s^2*y → x*t<2*s → y*s<2*t →
    ∃ a b : ℕ, a*b=m ∧ ¬p∣a ∧ ¬p∣b ∧
      ((s=p*a ∧ t=p^2*b ∧ x=0) ∨ (t=p*a ∧ s=p^2*b ∧ y=0))

def H2 : Prop :=
  ∀ (N q m b : ℕ) [NeZero N], q.Prime → ¬ q∣m → N=m*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → (∀ u : (ZMod N)ˣ, nu S u=0) →
    ∀ y : ZMod N, m.Coprime y.val → S.card*q^2 ∣ T.card^2*nu S y

def H3 : Prop :=
  ∀ (N p q r i j a b : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    i≤1 → j≤1 → N=p^3*q^(i+1)*r^(j+1) → a*b=q^(i+1)*r^(j+1) → ¬p∣a → ¬p∣b →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card=p*a → T.card=p^2*b → nu S 1=0 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ l : ℕ, l.Prime → 2<l → l^2∣N → l∣S.card →
      ∀ h : ℕ, l∣(S.filter fun x => x.val%l=h).card) →
    (∀ l m k : ℕ, l.Prime → ¬l∣m → N=m*l^(k+1) →
      ∀ y : ZMod N, m.Coprime y.val → S.card*l^2 ∣ T.card^2*nu S y) → False

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m ∣ p^d+1) →
    (∀ q m b : ℕ, q.Prime → ¬ q ∣ m → 2 ≤ b → N=m*q^(b+1) → 2*q ≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ m a : ℕ, (¬ 2 ∣ m) → N=m*2^(a+1) → (∃ d : ℕ, m ∣ 2^d+1) →
      a=1 ∧ 2 ∣ S.card ∧ 2 ∣ T.card) →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
      N=p^(a+1)*q^(b+1)*r^(c+1) →
      (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
      (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
      (∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
      ∀ r : ℕ, r.Prime → 2<r → r^2∣N →
      (∀ p : ℕ, p.Prime → p∣N → p≠r → ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
      ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
        (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
      ∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
      N=p^(a+1)*q^(b+1)*r^(c+1) →
      (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
      ∀ x y z i j k : ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
        2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
      (∀ X ∈ [S,T], ∀ p : ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
      ∀ i : ℕ, p∣(X.filter fun x => x.val%p=i).card) →
      (∀ p q r i j : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
      i≤1 → j≤1 → N≠p^3*q^(i+1)*r^(j+1)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro split gain single rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop ?_
  intro p q r i j hp hq hr pq pr qr hi hj eq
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
    · exact sorted p q r 2 i j hp hq hr h qr eq
    rcases lt_or_gt_of_ne pr with u|u
    · exact sorted q p r i 2 j hq hp hr h u (by rw [eq,mul_comm (p^3)])
    · exact sorted q r p i j 2 hq hr hp qr u (by rw [eq];ring)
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
  obtain ⟨a,b,ab,pa,pb,h⟩ := split p _ _ _ _ _ hp (hp.coprime_iff_not_dvd.mp co) free
    hd.1.card_pos hd.2.1.card_pos (by rw [card,eq,mul_assoc]) c.2.2 (ds 1).1 (dt 1).1 c.1 c.2.1
  have done (X Y : Finset (ZMod N)) (m : X∈[S,T]) (d : IsFormallyDual X Y)
      (px : IsPrimitive X) (py : IsPrimitive Y)
      (inv : ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u*y)=nu X y)
      (hx : X.card=p*a) (hy : Y.card=p^2*b) (z : nu X 1=0) : False := by
    refine single N p q r i j a b hp hq hr pq pr qr hi hj eq ab pa pb X Y d px py hx hy z inv (pop X m) ?_
    intro l k w hl no e
    apply gain N l k w hl no e X Y d
    intro u
    simpa [z] using inv u 1
  rcases h with ⟨s,t,z⟩|⟨t,s,z⟩
  · exact done S T (by simp) hd ps pt us s t z
  · exact done T S (by simp) (isFormallyDual_symm hd) pt ps ut t s z

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
