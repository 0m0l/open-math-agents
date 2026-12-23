import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Reduction of cube-free orders with four prime factors

For a prime power dividing one set size and coprime to the other,
the strict Fourier bound can use the totient ratio of the other size.
Applying the bound in both directions rules out all unequal sizes
and all nonsquare orders in the cube-free four-prime case. Separate
the remaining square case from orders with more primes or cubes.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N], ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    ∀ q e D H : ℕ, q.Prime → ¬ q∣S.card → q^(e+1)∣T.card →
    S.card.gcd (T.card^2)=D*H^2 → Squarefree D → q^(e+1)*S.card.totient<H*S.card

def H2 : Prop :=
  ∀ (N p q r l i j k m : ℕ) [NeZero N],
    p.Prime → q.Prime → r.Prime → l.Prime →
    p < q → q < r → r < l →
    i ≤ 1 → j ≤ 1 → k ≤ 1 → m ≤ 1 →
    N = p ^ (i + 1) * q ^ (j + 1) * r ^ (k + 1) * l ^ (m + 1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N →
    (∀ q0 e D H : ℕ, q0.Prime → ¬ q0 ∣ S.card → q0 ^ (e + 1) ∣ T.card →
      S.card.gcd (T.card ^ 2) = D * H ^ 2 → Squarefree D →
      q0 ^ (e + 1) * S.card.totient < H * S.card) →
    (∀ q0 e D H : ℕ, q0.Prime → ¬ q0 ∣ T.card → q0 ^ (e + 1) ∣ S.card →
      T.card.gcd (S.card ^ 2) = D * H ^ 2 → Squarefree D →
      q0 ^ (e + 1) * T.card.totient < H * T.card) →
    i = 1 ∧ j = 1 ∧ k = 1 ∧ m = 1 ∧ S.card = p * q * r * l ∧ T.card = p * q * r * l

def H3 : Prop :=
  ∀ (N p q r l:ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → l.Prime →
    p<q → q<r → r<l → N=(p*q*r*l)^2 →
    (∀ p m a:ℕ, p.Prime → ¬ p∣m → 2<p → N=m*p^(a+1) → ∀ d:ℕ, ¬ m∣p^d+1) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → S.card=p*q*r*l → T.card=p*q*r*l →
  (∀ m a:ℕ, (¬ 2∣m) → N=m*2^(a+1) → (∃ d:ℕ, m∣2^d+1) →
  a=1 ∧ 2∣S.card ∧ 2∣T.card) →
  (∀ y : ZMod N, S.card∣T.card^2*nu S y ∧ (y≠0 → nu S y<S.card)) →
  (∀ y : ZMod N, T.card∣S.card^2*nu T y ∧ (y≠0 → nu T y<T.card)) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
  (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) →
  (S.card=T.card → nu S 1=1 → nu T 1=1 →
  ∀ r:ℕ, r.Prime → 2<r → r^2∣N →
  (∀ p:ℕ, p.Prime → p∣N → p≠r → ∃ k a j:ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x)) →
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime → 2<p → p^2∣N → p∣X.card →
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card) →
  False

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
  (S.card=T.card→ nu S 1=1→ nu T 1=1→
  ∀ r:ℕ, r.Prime→2<r→ r^2∣N→
  (∀ p:ℕ, p.Prime→ p∣N→ p≠r→∃ k a j:ℕ, N=k*p^a∧(1+N/r)%k=p^j%k)→
  ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
    (∑ x ∈ S, chi N ↑u x)=∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x))→
  (S.card=T.card→ nu S 1=1→ nu T 1=1→
  ∀ p q r a b c:ℕ, p.Prime→ q.Prime→ r.Prime→ p<q→ q<r→
  N=p^(a+1)*q^(b+1)*r^(c+1)→
  (p=2∨p=3∧(q≤7∨q=11∧r≤19)) ∨
  ∀ x y z i j k:ℕ, x.Prime→ y.Prime→ z.Prime→ x≠y→ x≠z→ y≠z→
    2<z→2≤k→N=x^i*y^j*z^k→ z∣x-1∨z∣y-1∨z^k∣x^(z-1)-1∨z^k∣y^(z-1)-1)→
  (∀ X ∈ [S,T], ∀ p:ℕ, p.Prime→2<p→ p^2∣N→ p∣X.card→
  ∀ i:ℕ, p∣(X.filter fun x => x.val%p=i).card)→
  (∀ p q r k e f:ℕ, p.Prime→ q.Prime→ r.Prime→ p≠q→ p≠r→ q<r→
    e≤1→ f≤1→N≠p^(k+1)*q^(e+1)*r^(f+1))→
  (∀ s t:ℕ, (s=S.card∧t=T.card)∨(s=T.card∧t=S.card)→
    ∀ (q r E k D H:ℕ), q.Prime→ r.Prime→ q∣N→ r∣N→1<E→E∣(q*r)^k→
      E∣t→E.Coprime s→ s.gcd (t^2)=D*H^2→Squarefree D→E*N.totient<H*N)→
  (∀ p q r l i j k m:ℕ, p.Prime→ q.Prime→ r.Prime→ l.Prime→
    p<q→ q<r→ r < l→ i≤1→ j≤1→ k≤1→ m≤1→
    N≠p^(i+1)*q^(j+1)*r^(k+1)*l^(m+1))→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro single equal square rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases phase powers pop triple limit
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases phase powers pop triple limit ?_
  intro p q r l i j k m hp hq hr hl pq qr rl hi hj hk hm eq
  obtain ⟨_,_,_,_,cs,ct⟩ := equal N p q r l i j k m hp hq hr hl pq qr rl hi hj hk hm eq
    S T hd ps pt card (single N S T hd ps us) (single N T S (isFormallyDual_symm hd) pt ut)
  have shape : N=(p*q*r*l)^2 := by rw [← card,cs,ct,pow_two]
  exact square N p q r l hp hq hr hl pq qr rl shape sc S T hd ps pt card cs ct
    exc ds dt us ut phase pop

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
