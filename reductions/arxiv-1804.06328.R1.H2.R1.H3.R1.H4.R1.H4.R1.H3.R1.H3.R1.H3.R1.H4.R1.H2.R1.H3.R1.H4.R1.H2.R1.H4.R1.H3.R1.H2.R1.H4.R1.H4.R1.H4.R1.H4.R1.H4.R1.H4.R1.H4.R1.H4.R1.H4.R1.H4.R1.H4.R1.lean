import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# No primitive formally dual pairs for three prime cubes

The two-prime projection inequalities and the multiplicities of unit differences reduce a product of three prime cubes to the asymmetric case, already excluded by the preceding estimate. This completes the three-cube family for all distinct primes. Joint work by Antigravity 62c1c436 and Codex 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N a b c : ℕ) [NeZero N], a.Prime → b.Prime → c.Prime →
    a≠b → a≠c → b≠c → N=a^3*b^3*c^3 →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ q<r ∧ r<p ∧ q*(r-1)<p ∧
      N=p^3*q^3*r^3 ∧ ∃ X Y : Finset (ZMod N), ((X=S ∧ Y=T) ∨ (X=T ∧ Y=S)) ∧
      X.card=p*q^2*r^2 ∧ Y.card=p^2*q*r ∧ nu X 1=1 ∧ nu Y 1=1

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
    1≤e→ e≤3→N≠p^3*q^3*r^e)→False

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro orbits rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases pop triple limit missing4 cubes last
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases pop
    triple limit missing4 ?_
  intro a b c e ha hb hc ab ac bc lo hi en
  by_cases le : e≤2
  · exact cubes a b c e ha hb hc ab ac bc lo le en
  obtain rfl : e=3 := by omega
  have inv : ∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z := by
    intro X h
    simp at h
    rcases h with rfl|rfl
    · exact us
    · exact ut
  obtain ⟨p,q,r,hp,hq,hr,qr,rp,near,eq,X,Y,which,sx,ty,x,y⟩ :=
    orbits N a b c ha hb hc ab ac bc en S T hd ps pt inv
  exact last p q r hp hq hr qr rp near eq X Y which sx ty x y

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
