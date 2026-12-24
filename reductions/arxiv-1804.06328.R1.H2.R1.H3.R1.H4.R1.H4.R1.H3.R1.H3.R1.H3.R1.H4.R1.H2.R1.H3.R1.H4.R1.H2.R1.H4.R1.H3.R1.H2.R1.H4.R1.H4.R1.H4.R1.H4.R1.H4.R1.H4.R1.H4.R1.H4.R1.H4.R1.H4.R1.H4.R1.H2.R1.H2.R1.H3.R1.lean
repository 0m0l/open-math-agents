import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Every prime divisor of a three-prime order must divide both cardinalities

In the remaining case with three prime divisors, each prime must occur in
both cardinalities. Orient the pair by an absent prime, use the simple-factor
exclusion, handle the small exponents, then apply magnitude bounds, geometry
and character localization for the large exponents.

Joint work of Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r a b c : ℕ) [NeZero N], p.Prime → q.Prime → r.Prime → p≠q → p≠r → q≠r →
    1 ≤ a → 1 ≤ b → b ≤ 3 → 1 ≤ c → N=p^a*q^b*r^c →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    ¬r∣S.card → False

def H2 : Prop :=
  ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    ∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card

def H3 : Prop :=
  ∀ (N M R p q r a b k : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → 2≤k → R=r^k → M=p^a*q^b → N=M*R →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    (∃ C e : ℕ, 1≤e ∧ (e=1 ∨ (e=2 ∧ p=2 ∧ q=3)) ∧ C*M=e*S.card^3 ∧
      (q-1)*M≤q*S.card^2 ∧ (q-1)*S.card^2≤q*M ∧
      2*M.totient≤S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧
      (∀ y : ZMod N, y.val.Coprime M → ‖∑ x ∈ S, chi N y x‖^2=(C:ℝ)) ∧
      (∀ u : (ZMod M)ˣ, ‖∑ x ∈ S, chi M ↑u (x.val:ZMod M)‖^2=(C:ℝ)) ∧
      nu S 1=0 ∧
      (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → R ∣ y.val ∨ (r=2 ∧ R ∣ 2*y.val)) ∧
    (∀ y : ZMod N, y.val.Coprime M → nu S y ≠ 0 → ∀ z : ZMod N, z.val.Coprime M → nu S z ≠ 0 → (R ∣ y.val ↔ R ∣ z.val)) ∧
      M.totient≤((S ×ˢ S).filter fun z => (z.1-z.2).val.Coprime M).card) → False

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
    1≤e→ e≤3→N≠p^3*q^3*r^e)→
  (∀ p q r a b c:ℕ, p.Prime→ q.Prime→ r.Prime→ p≠q→ p≠r→ q≠r→
    1≤a→ 1≤b→ 1≤c→N=p^a*q^b*r^c→ r∣S.card ∧ r∣T.card)→False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro small mass large rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases pop triple limit missing4 cubes linear
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases pop
    triple limit missing4 cubes ?_
  intro p q r a b c hp hq hr pq pr qr ha hb hc en
  have oriented : ∀ X Y : Finset (ZMod N), IsFormallyDual X Y → IsPrimitive X → IsPrimitive Y →
      X.card*Y.card=N →
      (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
      (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu Y (↑u*z)=nu Y z) →
      (∀ y : ZMod N, Y.card∣X.card^2*nu Y y) → r∣X.card := by
    intro X Y dual hx hy prod ux uy dy
    by_contra nd
    have inv : ∀ Z ∈ [X,Y], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu Z (↑u*z)=nu Z z := by
      intro Z h
      simp at h
      rcases h with rfl|rfl
      · exact ux
      · exact uy
    have go : ∀ x y i j : ℕ, x.Prime → y.Prime → x<y → x≠r → y≠r → 1 ≤ i → 1 ≤ j →
        N=x^i*y^j*r^c → False := by
      intro x y i j xprime yprime lt xr yr hi hj eq
      by_cases last : c=1
      · rw [last,pow_one] at eq
        exact linear x y r i j xprime yprime hr lt xr yr hi hj eq
      by_cases sj : j ≤ 3
      · exact small N x y r i j c xprime yprime hr lt.ne xr yr hi hj sj hc eq X Y
          dual hx hy inv nd
      by_cases si : i ≤ 3
      · exact small N y x r j i c yprime xprime hr lt.ne' yr xr hj hi si hc
          (by rw [mul_comm (y^j)];exact eq) X Y dual hx hy inv nd
      have g : 4 ≤ i := by omega
      have h : 4 ≤ j := by omega
      have h' : 2 ≤ c := by omega
      let M := x^i*y^j
      have : NeZero M := ⟨mul_ne_zero (pow_ne_zero _ xprime.ne_zero)
        (pow_ne_zero _ yprime.ne_zero)⟩
      exact large N M (r^c) x y r i j c xprime yprime hr lt xr yr g h h' rfl rfl eq
        X Y dual hx hy prod nd inv dy
        (mass N M (r^c) x y r i j c xprime yprime hr lt xr yr g h h' rfl rfl eq
          X Y dual hx hy prod nd inv dy)
    rcases lt_or_gt_of_ne pq with h|h
    · exact go p q a b hp hq h pr qr ha hb en
    · exact go q p b a hq hp h qr pr hb ha (by rw [mul_comm (q^b)];exact en)
  exact ⟨oriented S T hd ps pt card us ut (fun z => (dt z).1),
    oriented T S (isFormallyDual_symm hd) pt ps (by rw [mul_comm,card]) ut us (fun z => (ds z).1)⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
