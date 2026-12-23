import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Excluding the orders with two cubes and a prime or prime square

For three distinct primes and e equal to one or two, rule out every distribution of the factors of p³ q³ r^e between the two primitive sets. A projected difference bound and a minimum gcd estimate resolve complementary splits. Joint work by Gemini and Codex 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p r : ℕ) [NeZero N], p.Prime → r.Prime → p ≠ r → p ∣ N → r ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u * y) = nu S y) →
    let a := N.factorization p
    let b := N.factorization r
    let M := p ^ a * r ^ b
    ∃ D : ℕ, 0 < D ∧ S.card ^ 2 ∣ M * T.card * D ∧
      p ^ (a - 1) * (p - 1) * r ^ b * D ≤ S.card ^ 2 ∧
      (¬ r ∣ S.card → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2) ∧
      (p < r → p ^ (a - 1) * (p - 1) * r ^ b * D < S.card ^ 2)

def H2 : Prop :=
  ∀ (N p q r e : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    1 ≤ e → e ≤ 2 → N=p^3*q^3*r^e →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu S (↑u*z)=nu S z) →
    ∀ a : ℕ, a ≤ e → S.card≠p*q*r^a

def H3 : Prop :=
  ∀ (N p q r e : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
    1 ≤ e → e ≤ 2 → N = p ^ 3 * q ^ 3 * r ^ e →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card * T.card = N →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    (∀ X ∈ [S, T], X.card ≠ p * q * r) →
    (∀ s t : ℕ, (s = S.card ∧ t = T.card) ∨ (s = T.card ∧ t = S.card) → (
      ∀ p0 r0 : ℕ, p0.Prime → r0.Prime → p0 ≠ r0 → p0 ∣ N → r0 ∣ N →
        let a := N.factorization p0
        let b := N.factorization r0
        ∃ D : ℕ, 0 < D ∧ s ^ 2 ∣ p0 ^ a * r0 ^ b * t * D ∧
          p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D ≤ s ^ 2 ∧
          (¬ r0 ∣ s → p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D < s ^ 2) ∧
          (p0 < r0 → p0 ^ (a - 1) * (p0 - 1) * r0 ^ b * D < s ^ 2))) →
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
    1≤e→ e≤2→N≠p^3*q^3*r^e)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro proj sparse arith rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other
    cases phase _powers pop triple limit missing4
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases phase pop
    triple limit missing4 ?_
  intro p q r e hp hq hr pq pr qr lo hi en
  refine arith N p q r e hp hq hr pq pr qr lo hi en S T hd ps pt card ?_ ?_ ?_
  · intro X h
    simp at h
    rcases h with rfl|rfl
    · exact us
    · exact ut
  · intro X h
    simp at h
    rcases h with rfl|rfl
    · simpa only [pow_one] using sparse N p q r e hp hq hr pq pr qr lo hi en
        _ _ hd ps us 1 lo
    · simpa only [pow_one] using sparse N p q r e hp hq hr pq pr qr lo hi en
        _ _ (isFormallyDual_symm hd) pt ut 1 lo
  · intro s t which
    rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact fun a b ha hb ne da db => proj N a b ha hb ne da db S T hd ps us
    · exact fun a b ha hb ne da db => proj N a b ha hb ne da db T S
        (isFormallyDual_symm hd) pt ut

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
