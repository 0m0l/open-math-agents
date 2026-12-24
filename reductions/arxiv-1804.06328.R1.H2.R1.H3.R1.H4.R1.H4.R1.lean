import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# An exponent two in the order of a cyclic group

For N = p² q^(r+1) with q odd, the count of differences in a given
nonzero class modulo q is a multiple of p q^r. A directed moment
rules out the uniform case. The units then use the whole remaining
count. Fourier inversion on the quotient of order N/p now gives an
impossible divisibility. Compare the restrictions on two prime divisors
in Malikiosis, arXiv:1704.04183, section 7. Joint work by Codex
d6d80914 and 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < q →
    N=p^2*q^(r+1) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    S.card = T.card → p ∣ S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1 = 1 →
    ∀ y : ZMod N, p ∣ y.val → ¬ q ∣ y.val → nu S y = 0

def H2 : Prop :=
  ∀ (N p q r : ℕ) [NeZero N], p.Prime → q.Prime → p ≠ q → 2 < q →
    N=p^2*q^(r+1) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1 = 1 →
    (∀ y : ZMod N, p ∣ y.val → ¬ q ∣ y.val → nu T y = 0) → False

def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N=p^(a+1)*q^(b+1) →
        1<a ∧ 0<b ∧ (b=1 → p=2) ∧ p∣S.card ∧ p∣T.card ∧ q∣S.card ∧ q∣T.card ∧
        0 < nu S 1 ∧ 0 < nu T 1 ∧ nu S 1 ≤ 2 ∧ nu T 1 ≤ 2 ∧
        (q-1)*nu S 1*T.card ≤ q*S.card ∧ (q-1)*nu T 1*S.card ≤ q*T.card ∧
        (a=1 ∨ b=1 → S.card=T.card ∧ nu S 1=1 ∧ nu T 1=1)) →
      False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro saturate periods other N _ four ns np S T ht hs ht' card nc ds dt us ut info
  apply other N four ns np S T ht hs ht' card nc ds dt us ut
  intro p q a b hp hq lt eq
  obtain ⟨ap,bp,ps,pt,qs,qt,s,t,s2,t2,bs,bt,sizes⟩ := info p q a b hp hq lt eq
  have two := hp.two_le
  have a2 : 1<a := by
    by_contra! h
    have e : a=1 := by omega
    obtain ⟨sz,x,y⟩ := sizes (Or.inl e)
    rw [e] at eq
    exact periods N p q b hp hq lt.ne (by omega) eq S T ht us x
      (saturate N p q b hp hq lt.ne (by omega) eq T S (isFormallyDual_symm ht) sz.symm pt ut y)
  have ex (e : b=1) : p=2 := by
    by_contra ne
    obtain ⟨sz,x,y⟩ := sizes (Or.inr e)
    rw [e,mul_comm] at eq
    exact periods N q p a hq hp lt.ne' (by omega) eq S T ht us x
      (saturate N q p a hq hp lt.ne' (by omega) eq T S (isFormallyDual_symm ht) sz.symm qt ut y)
  exact ⟨a2,bp,ex,ps,pt,qs,qt,s,t,s2,t2,bs,bt,sizes⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1
