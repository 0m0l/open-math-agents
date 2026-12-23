import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
import Mathlib

/-!
# A multiplier test for equal-sized formally dual sets

For an odd prime r whose square divides N, test the multiplier 1+N/r
on each prime-to-p component at every other prime p dividing N.
Ideal divisibility and a norm argument give a phase shift of order r.
Averaging its iterates isolates one residue class modulo r. Parseval
then bounds the totient of N, with a stronger bound when r is three.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N r : ℕ) [NeZero N], r.Prime → 2<r → r^2∣N →
    (∀ p : ℕ, p.Prime → p∣N → p≠r →
      ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s)

def H2 : Prop :=
  ∀ (N r : ℕ) [NeZero N], r^2∣N → 0<r →
    ∀ (S : Finset (ZMod N)) (c : ZMod N),
    (∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) →
    ∀ u : (ZMod N)ˣ, (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x

def H3 : Prop :=
  ∀ (N l : ℕ) [NeZero N], l.Prime → l ∣ N →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card=T.card → S.card*T.card=N →
    (∀ u : (ZMod N)ˣ, nu S ↑u=1) → (∀ u : (ZMod N)ˣ, nu T ↑u=1) →
    ∀ c : ZMod N, (∀ u : (ZMod N)ˣ,
      (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % l=c.val % l, chi N ↑u x) →
    N.totient^2 + N*N.totient ≤ N^2 ∧ (l=3 → 3*N.totient^2 ≤ N^2)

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
        (nu S 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l^2 ∣ T.card ∧ l^3 ∣ N) ∧
        (nu T 1=0 → ∃ l : ℕ, l.Prime ∧ l ∣ T.card ∧ l^2 ∣ S.card ∧ l^3 ∣ N)) →
      (∀ p q r a b c : ℕ, p.Prime → q.Prime → r.Prime → p<q → q<r →
        N=p^(a+1)*q^(b+1)*r^(c+1) →
        (q-1)*(r-1)*nu S 1*T.card ≤ q*r*S.card ∧
        (q-1)*(r-1)*nu T 1*S.card ≤ q*r*T.card ∧
        ((∃ l : ℕ, l.Prime ∧ l ∣ S.card ∧ l ∣ T.card ∧ l^3 ∣ N) ∨
          (S.card=p*q*r ∧ T.card=p*q*r ∧ N=(p*q*r)^2 ∧ nu S 1=1 ∧ nu T 1=1))) →
      (S.card=T.card → nu S 1=1 → nu T 1=1 →
        ∀ r : ℕ, r.Prime → 2<r → r^2∣N →
        (∀ p : ℕ, p.Prime → p∣N → p≠r → ∃ k a j : ℕ, N=k*p^a ∧ (1+N/r)%k=p^j%k) →
        ∃ c : ZMod N, (∀ u : (ZMod N)ˣ,
          (∑ x ∈ S, chi N ↑u x) = ∑ x ∈ S with x.val % r=c.val % r, chi N ↑u x) ∧
          N.totient^2 + N*N.totient ≤ N^2 ∧ (r=3 → 3*N.totient^2 ≤ N^2)) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro mult concentrate parseval rest N _ four ns np sc bound S T hd ps pt card nc exc ds dt us ut other zero cases
  refine rest N four ns np sc bound S T hd ps pt card nc exc ds dt us ut other zero cases ?_
  intro same os ot r hr gt d ex
  obtain ⟨c,act⟩ := mult N r hr gt d ex S T hd card ut ot
  have e := concentrate N r d hr.pos S c act
  exact ⟨c,e,parseval N r hr (dvd_trans (dvd_pow_self r (by decide : 2≠0)) d) S T hd same card
    (fun u => by simpa [os] using us u 1) (fun u => by simpa [ot] using ut u 1) c e⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1
