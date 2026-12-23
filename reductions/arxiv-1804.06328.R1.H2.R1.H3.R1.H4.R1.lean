import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1
import Mathlib

/-!
# Two prime divisors of a cyclic order

For N with exactly two prime divisors, each must divide both set sizes.
If either exponent is two the sizes coincide, and each unit difference occurs
exactly once in either set. We use a class count modulo the smaller prime
and divisibility of the scaled difference multiplicities. Compare the
classical restrictions in Malikiosis, arXiv:1704.04183, section 7.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
open OMA.S_arxiv_1804_06328

def H1 : Prop :=
  ∀ (N p q a b : ℕ) [NeZero N], p.Prime → q.Prime → p < q →
    N=p^(a+1)*q^(b+1) → ∀ S : Finset (ZMod N), S.Nonempty → IsPrimitive S →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) →
    0 < nu S 1 ∧ (q-1)*nu S 1*N ≤ q*S.card^2

def H2 : Prop :=
  ∀ p q a b s t x y : ℕ, p.Prime → q.Prime → p < q →
    0 < s → 0 < t → s*t=p^(a+1)*q^(b+1) →
    0 < x → 0 < y → s ∣ t^2*x → t ∣ s^2*y →
    (q-1)*x*t ≤ q*s → (q-1)*y*s ≤ q*t →
    0<a ∧ 0<b ∧ p∣s ∧ p∣t ∧ q∣s ∧ q∣t ∧ x≤2 ∧ y≤2

def H3 : Prop :=
  ∀ p q a b s t x y : ℕ, p.Prime → q.Prime → p < q →
    0 < s → 0 < t → s*t=p^(a+1)*q^(b+1) →
    0 < x → 0 < y → (q-1)*x*t ≤ q*s → (q-1)*y*s ≤ q*t →
    p∣s → p∣t → q∣s → q∣t → a=1 ∨ b=1 →
    s=t ∧ x=1 ∧ y=1

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N=p^(a+1)*q^(b+1) →
        0<a ∧ 0<b ∧ p∣S.card ∧ p∣T.card ∧ q∣S.card ∧ q∣T.card ∧
        0 < nu S 1 ∧ 0 < nu T 1 ∧ nu S 1 ≤ 2 ∧ nu T 1 ≤ 2 ∧
        (q-1)*nu S 1*T.card ≤ q*S.card ∧ (q-1)*nu T 1*S.card ≤ q*T.card ∧
        (a=1 ∨ b=1 → S.card=T.card ∧ nu S 1=1 ∧ nu T 1=1)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1.H4 := by
  intro projection arithmetic balanced other N _ four ns np S T ht hs ht' card nc ds dt us ut
  apply other N four ns np S T ht hs ht' card nc ds dt us ut
  intro p q a b hp hq lt eq
  have sp := ht.1.card_pos
  have tp := ht.2.1.card_pos
  obtain ⟨ps,bs⟩ := projection N p q a b hp hq lt eq S ht.1 hs us
  obtain ⟨pt,bt⟩ := projection N p q a b hp hq lt eq T ht.2.1 ht' ut
  have A : (q-1)*nu S 1*T.card ≤ q*S.card := by
    apply le_of_mul_le_mul_right _ sp
    rw [mul_assoc, mul_comm T.card, card, mul_assoc q, ← sq]
    exact bs
  have B : (q-1)*nu T 1*S.card ≤ q*T.card := by
    apply le_of_mul_le_mul_right _ tp
    rw [mul_assoc,card,mul_assoc q,← sq]
    exact bt
  obtain ⟨ha,hb,pp,pr,qp,qr,xs,xt⟩ := arithmetic p q a b _ _ _ _ hp hq lt sp tp
    (card.trans eq) ps pt (ds 1).1 (dt 1).1 A B
  exact ⟨ha,hb,pp,pr,qp,qr,ps,pt,xs,xt,A,B,balanced p q a b _ _ _ _ hp hq lt
    sp tp (card.trans eq) ps pt A B pp pr qp qr⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
