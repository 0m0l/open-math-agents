import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# The even power exclusion and a bound for one-sided divisors

Descent and projected counts exclude the remaining balanced case
when the unrestricted prime is two. For general orders use a smallest
gcd among differences coprime to a prescribed divisor. The resulting
Fourier divisibility restricts one-sided factors of the two sizes.
Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma single {q m s : ℕ} (hq : q.Prime) (co : q.Coprime m)
    (e : s^2=q*m) : False := by
  have d := hq.dvd_of_dvd_pow (show q ∣ s^2 from ⟨m,e⟩)
  have f : q*q ∣ q*m := by rw [← e,pow_two];exact Nat.mul_dvd_mul d d
  exact hq.coprime_iff_not_dvd.mp co (Nat.dvd_of_mul_dvd_mul_left hq.pos f)

def H1 : Prop :=
  ∀ (N a q r : ℕ) [NeZero N], 1 ≤ a → q.Prime → r.Prime → 2 < q → q < r →
      N = (2 ^ a * q * r) ^ 2 →
      ∀ S T : Finset (ZMod N), IsFormallyDual S T →
      S.card = 2 ^ a * q * r → T.card = 2 ^ a * q * r →
      0 < nu S 1 →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) → False

def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    ∀ x : ZMod N, let d := x.val.gcd N
    (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y=0) →
    S.card*d^2 ∣ T.card^2*nu S x

def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    (∀ x : ZMod N, let d := x.val.gcd N
      (∀ y : ZMod N, y.val.gcd N ∣ d → y.val.gcd N ≠ d → nu S y=0) →
      S.card*d^2 ∣ T.card^2*nu S x) →
    ∀ (q r E k D H : ℕ), q.Prime → r.Prime → q∣N → r∣N → 1<E → E∣(q*r)^k →
      E∣T.card → E.Coprime S.card → S.card.gcd (T.card^2)=D*H^2 → Squarefree D → E*N.totient<H*N

def H4 : Prop :=
  ∀ (N:ℕ) [NeZero N], N≠4 → ¬ Squarefree N →
    (∀ p m:ℕ, p.Prime → N≠p^(m+1)) →
    (∀ p m a:ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d:ℕ, ¬ m∣p^d+1) →
    (∀ q m b:ℕ, q.Prime → ¬ q∣m → 2≤b → N=m*q^(b+1) → 2*q≤ m) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
  S.card*T.card=N → ¬ Nat.Coprime S.card T.card →
  (∀ m a:ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d:ℕ, m∣2^d+1) →
  a=1 ∧ 2∣S.card ∧ 2∣T.card) →
  (∀ y : ZMod N, S.card∣T.card^2*nu S y ∧ (y≠0 → nu S y<S.card)) →
  (∀ y : ZMod N, T.card∣S.card^2*nu T y ∧ (y≠0 → nu T y<T.card)) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
  (∀ p q a b:ℕ, p.Prime → q.Prime → p<q → N≠p^(a+1)*q^(b+1)) →
  (∀ p q r a b c:ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
  N=p^(a+1)*q^(b+1)*r^(c+1) →
  (q-1)*(r-1)*nu S 1*T.card≤q*r*S.card ∧
  (q-1)*(r-1)*nu T 1*S.card≤q*r*T.card ∧
  (∃ l:ℕ, l.Prime ∧ l∣S.card ∧ l∣T.card ∧ l^3∣N)) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ r:ℕ, r.Prime → 2<r → r^2∣N →
  (∀ p:ℕ, p.Prime → p∣N → p≠r → ∃ k a j:ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ p q r a b c:ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
  N=p^(a+1)*q^(b+1)*r^(c+1) →
  (p=2 ∨ p=3 ∧ (q≤7 ∨ q=11 ∧ r≤19)) ∨
  ∀ x y z i j k:ℕ, x.Prime → y.Prime → z.Prime → x≠y → x≠z → y≠z →
    2<z → 2≤k → N=x^i*y^j*z^k → z∣x-1 ∨ z∣y-1 ∨ z^k∣x^(z-1)-1 ∨ z^k∣y^(z-1)-1) →
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card) →
  (∀ p q r k e f:ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    e≤1 → f≤1 → N≠p^(k+1)*q^(e+1)*r^(f+1)) →
  (∀ s t:ℕ, (s=S.card ∧ t=T.card) ∨ (s=T.card ∧ t=S.card) →
    ∀ (q r E k D H:ℕ), q.Prime → r.Prime → q∣N → r∣N → 1<E → E∣(q*r)^k →
      E∣t → E.Coprime s → s.gcd (t^2)=D*H^2 → Squarefree D → E*N.totient<H*N) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro even gain limit rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop bal odd
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase powers pop ?_ ?_
  · intro p q r k e f hp hq hr pq pr qr he hf eq
    obtain ⟨sz,x,_⟩ := bal p q r k e f hp hq hr pq pr qr he hf eq
    have n : S.card^2=N := by rw [pow_two];exact (congrArg (S.card*·) sz).trans card
    have h := n.trans eq
    have pp := (Nat.coprime_primes hp hq).mpr pq
    have rr := (Nat.coprime_primes hp hr).mpr pr
    have qq := (Nat.coprime_primes hq hr).mpr qr.ne
    have ei : e=1 := by
      by_contra! h1
      apply single (s:=S.card) hq ((pp.symm.pow_right (k+1)).mul_right (qq.pow_right (f+1)))
      rw [h,show e=0 by omega];ring
    have fi : f=1 := by
      by_contra! h1
      apply single (s:=S.card) hr ((rr.symm.pow_right (k+1)).mul_right (qq.symm.pow_right (e+1)))
      rw [h,show f=0 by omega];ring
    subst e f
    change N=p^(k+1)*q^2*r^2 at eq
    change S.card^2=p^(k+1)*q^2*r^2 at h
    have kl : 1≤k := by
      by_contra! h1
      apply single (s:=S.card) hp ((pp.pow_right 2).mul_right (rr.pow_right 2))
      rw [h,show k=0 by omega];ring
    rcases (show p=2 ∨ 2<p by have := hp.two_le;omega) with ep|op
    · subst p
      have q2 : 2<q := lt_of_le_of_ne hq.two_le pq
      have d : q*r∣S.card := by
        have v : q*r∣S.card^2 := by
          rw [h,mul_assoc]
          exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul (dvd_pow_self _ (by decide : 2≠0))
            (dvd_pow_self _ (by decide : 2≠0))) _
        exact qq.mul_dvd_of_dvd_of_dvd (hq.dvd_of_dvd_pow ((dvd_mul_right q r).trans v))
          (hr.dvd_of_dvd_pow ((dvd_mul_left r q).trans v))
      obtain ⟨u,hu⟩ := d
      have u2 : u^2=2^(k+1) := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos (Nat.mul_pos hq.pos hr.pos) 2)
        rw [← mul_pow,← hu,h];ring
      obtain ⟨a,_,ea⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show u∣2^(k+1) by rw [← u2,pow_two];exact dvd_mul_right _ _)
      have ha : 1≤a := by
        by_contra! aa
        rw [ea,show a=0 by omega,pow_zero,one_pow] at u2
        have v : 2∣1 := by rw [u2];exact dvd_pow_self _ (by omega)
        exact (by decide : ¬2∣1) v
      have sca : S.card=2^a*q*r := by rw [hu,ea];ring
      exact even N a q r ha hq hr q2 qr (by rw [← sca,n]) S T hd sca
        (sz.symm.trans sca) (by omega) us
    · exact odd p q r (k-1) hp hq hr pq pr qr op (by rwa [show k-1+2=k+1 by omega])
  · intro s t which
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact limit N S T hd ps us (gain N S T hd)
    · have h := isFormallyDual_symm hd
      exact limit N T S h pt ut (gain N T S h)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
