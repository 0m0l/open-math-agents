import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Reduce the three-prime case with one simple prime factor to localization estimates

To handle the case of one simple prime factor, choose the set of size prime to r.
The first step rules out all size bounds from the proposed character localization
by elementary inequalities, including the cubic maximum for the parity split.
The second step asks for this localization estimate at the two repeated primes.
The last step keeps the remainder of the cyclic conjecture.

Joint program with Codex d6d80914 and Antigravity 62c1c436.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (M p q a b s C E : ℕ), p.Prime → q.Prime → p<q → 4≤a → 4≤b →
    M=p^a*q^b → 0 < s → s^3 ≤ C*M → (q-1)*M ≤ q*s^2 → (q-1)*s^2 ≤ q*M →
    2*M.totient ≤ s^2 → (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) → E ≤ s →
    p*M.totient*C ≤ (p-1)*M*E →
    (5≤q → E^2+M.totient ≤ s^2 ∧ (p=2 → M.totient ≤ 2*E*(s-E))) →
    (q=3 → 2*M.totient ≤ (s-E)^2 ∨ E≤12) → False

def H2 : Prop :=
  ∀ (N M p q r a b : ℕ) [NeZero N] [NeZero M], p.Prime → q.Prime → r.Prime → p<q →
    p≠r → q≠r → 4≤a → 4≤b → M=p^a*q^b → N=M*r →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
    S.card*T.card=N → ¬r∣S.card →
    (∀ X ∈ [S,T], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
    (∀ y : ZMod N, T.card∣S.card^2*nu T y) →
    ∃ C E : ℕ, S.card^3 ≤ C*M ∧ (q-1)*M ≤ q*S.card^2 ∧ (q-1)*S.card^2 ≤ q*M ∧
      2*M.totient ≤ S.card^2 ∧ (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) ∧ E ≤ S.card ∧
      p*M.totient*C ≤ (p-1)*M*E ∧
      (5≤q → E^2+M.totient ≤ S.card^2 ∧ (p=2 → M.totient ≤ 2*E*(S.card-E))) ∧
      (q=3 → 2*M.totient ≤ (S.card-E)^2 ∨ E≤12)

def H3 : Prop :=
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
  (∀ p q r a b:ℕ, p.Prime→ q.Prime→ r.Prime→ p<q→ p≠r→ q≠r→
    1≤a→ 1≤b→N≠p^a*q^b*r)→False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro forbid locate rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut
    other cases pop triple limit missing4 cubes cube
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other cases pop
    triple limit missing4 cubes ?_
  intro p q r a b hp hq hr pq pr qr ha hb en
  have sm : ∀ x y i j : ℕ, x.Prime → y.Prime → x≠y → x≠r → y≠r → 1 ≤ i → 1 ≤ j → j≤3 →
      N≠x^i*y^j*r := by
    intro x y i j hx hy xy xr yr hi hj small e
    by_cases three : j=3
    · subst j
      exact cube x y r i hx hy hr xy xr yr hi e
    rcases lt_or_gt_of_ne yr with lt|lt
    · apply triple x y r (i-1) (j-1) 0 hx hy hr xy xr lt (by omega) (by omega)
      simpa only [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, zero_add, pow_one] using e
    · apply triple x r y (i-1) 0 (j-1) hx hr hy xr xy lt (by omega) (by omega)
      rw [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj, zero_add, pow_one, mul_right_comm]
      exact e
  have la : 4≤a := by
    by_contra! h
    exact sm q p b a hq hp pq.ne' qr pr hb ha (by omega) (by rw [mul_comm (q^b)]; exact en)
  have lb : 4≤b := by
    by_contra! h
    exact sm p q a b hp hq pq.ne pr qr ha hb (by omega) en
  let M := p^a*q^b
  have : NeZero M := ⟨mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero)⟩
  have aux : ∀ X Y : Finset (ZMod N), IsFormallyDual X Y → IsPrimitive X → IsPrimitive Y →
      X.card*Y.card=N → ¬r∣X.card →
      (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu X (↑u*z)=nu X z) →
      (∀ (u : (ZMod N)ˣ) (z : ZMod N), nu Y (↑u*z)=nu Y z) →
      (∀ y : ZMod N, Y.card∣X.card^2*nu Y y) → False := by
    intro X Y dual hx hy prod nd ux uy dy
    have inv : ∀ Z ∈ [X,Y], ∀ (u : (ZMod N)ˣ) (z : ZMod N), nu Z (↑u*z)=nu Z z := by
      intro Z h
      simp at h
      rcases h with rfl|rfl
      · exact ux
      · exact uy
    obtain ⟨C,E,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ :=
      locate N M p q r a b hp hq hr pq pr qr la lb rfl en X Y dual hx hy prod nd inv dy
    exact forbid M p q a b X.card C E hp hq pq la lb rfl dual.1.card_pos
      h1 h2 h3 h4 h5 h6 h7 h8 h9
  by_cases d : r∣S.card
  · have nt : ¬r∣T.card := by
      intro f
      have dr := Nat.mul_dvd_mul d f
      rw [card,en] at dr
      have dv := Nat.dvd_of_mul_dvd_mul_right hr.pos dr
      rcases hr.dvd_mul.mp dv with d'|d'
      · exact pr ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow d')).symm
      · exact qr ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow d')).symm
    exact aux T S (isFormallyDual_symm hd) pt ps (by rw [mul_comm,card]) nt ut us
      (fun z => (ds z).1)
  · exact aux S T hd ps pt card d us ut (fun z => (dt z).1)

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
