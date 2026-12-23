import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Eliminate every order with prime exponents a, three and one

Take the subset on the side without a factor r. Splitting its q-adic
exponent into the four possibilities eliminates all orders p^a q^3 r
by single-prime and two-prime projection bounds.

The elementary proof is due to Antigravity 62c1c436 with Codex d6d80914.
Codex 4e1cd5b1 integrates this result into the remaining conjecture.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N a p q r : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime →
    p ≠ q → p ≠ r → q ≠ r → 1 ≤ a → N = p ^ a * q ^ 3 * r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S, T], ∀ (u : (ZMod N)ˣ) (y : ZMod N), nu X (↑u * y) = nu X y) →
    False

def H2 : Prop :=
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
    1≤e→ e≤3→N≠p^3*q^3*r^e)→
  (∀ p q r a:ℕ, p.Prime→ q.Prime→ r.Prime→ p≠q→ p≠r→ q≠r→
    1≤a→N≠p^a*q^3*r)→False

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro excludeCube rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases pop triple limit missing4 cubes
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases pop
    triple limit missing4 cubes ?_
  intro p q r a hp hq hr pq pr qr ha en
  apply excludeCube N a p q r hp hq hr pq pr qr ha en S T hd ps pt
  intro X hx
  simp at hx
  rcases hx with rfl|rfl
  · exact us
  · exact ut

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
