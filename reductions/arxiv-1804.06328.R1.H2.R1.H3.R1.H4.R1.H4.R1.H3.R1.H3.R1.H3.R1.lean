import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
# A multiplier obstruction at two odd primes

Suppose 1+N/r is a power of the other prime modulo the exact r-part of N.
The multiplier fixes the prime ideals of the cyclotomic integer ring
that divide the character sum. The resulting phase relation forces
a partition into a residue class and points in whole prime cycles.
Counting unit differences in the smaller set rules this out.

Joint work by Codex 4e1cd5b1, Codex d6d80914 and Antigravity 62c1c436.
For context on field descent see Malikiosis, arXiv:1704.04183, sections 5–7.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

def H1 : Prop :=
  ∀ (N r s a b : ℕ) [NeZero N], r.Prime → s.Prime → 2 < r → 2 < s →
    2 ≤ a → 2 ≤ b → N=r^a*s^b →
    (∃ j : ℕ, (1+N/r)%(r^a) = s^j%(r^a)) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card*T.card = N →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s)

def H2 : Prop :=
  ∀ (N p q a b r : ℕ) [NeZero N], p.Prime → q.Prime → p < q → 2 < p →
    2 ≤ a → 2 ≤ b → N=p^a*q^b → (r=p ∨ r=q) →
    ∀ S : Finset (ZMod N), (∃ c : ZMod N, ∀ u : (ZMod N)ˣ,
      (∑ s ∈ S, chi N (↑u*(1 + ((N/r:ℕ) : ZMod N))) s) =
      chi N (↑u*((N/r:ℕ) : ZMod N)) c * ∑ s ∈ S, chi N ↑u s) →
    (∃ c : ZMod N, ∀ x ∈ S, x.val % r = c.val % r ∨
      (∀ k : ℕ, x + ((k*(N/p):ℕ) : ZMod N) ∈ S) ∨
      (∀ k : ℕ, x + ((k*(N/q):ℕ) : ZMod N) ∈ S))

def H3 : Prop :=
  ∀ (N p q a b r : ℕ) [NeZero N], p.Prime → q.Prime → p < q → 2 < p →
    2 ≤ a → 2 ≤ b → N=p^a*q^b → (r=p ∨ r=q) →
    (p=3 → 13 ≤ q) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → S.card ≤ T.card →
    S.card*T.card = N → (q-1)*T.card ≤ q*S.card →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y)=nu S y) → nu S 1=1 →
    (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y)=nu T y) → nu T 1=1 →
    (∃ c : ZMod N, ∀ x ∈ S, x.val % r = c.val % r ∨
      (∀ k : ℕ, x + ((k*(N/p):ℕ) : ZMod N) ∈ S) ∨
      (∀ k : ℕ, x + ((k*(N/q):ℕ) : ZMod N) ∈ S)) → False

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m ∣ p^d+1) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      (∀ p q a b : ℕ, p.Prime → q.Prime → p<q → N=p^(a+1)*q^(b+1) →
        1<a ∧ 1<b ∧ 2<p ∧ (∀ d : ℕ, ¬ q ∣ p^d+1) ∧ (∀ d : ℕ, ¬ p ∣ q^d+1) ∧
        (∀ j : ℕ, (1+N/p)%(p^(a+1)) ≠ q^j%(p^(a+1))) ∧
        (∀ j : ℕ, (1+N/q)%(q^(b+1)) ≠ p^j%(q^(b+1))) ∧
        p∣S.card ∧ p∣T.card ∧ q∣S.card ∧ q∣T.card ∧
        0 < nu S 1 ∧ 0 < nu T 1 ∧ nu S 1 = 1 ∧ nu T 1 = 1 ∧
        (q-1)*nu S 1*T.card ≤ q*S.card ∧ (q-1)*nu T 1*S.card ≤ q*T.card) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
  intro act support count other N _ four ns np sc S T hd ps pt card nc ds dt us ut info
  apply other N four ns np sc S T hd ps pt card nc ds dt us ut
  intro p q a b hp hq lt eq
  obtain ⟨ap,bp,bin,l,r,sp,tp,sq,tq,os,ot,ss,tt,A,B⟩ := info p q a b hp hq lt eq
  rw [ss,mul_one] at A
  rw [tt,mul_one] at B
  have large : p=3 → 13 ≤ q := by
    rintro rfl
    by_contra! h
    have d := r 1
    have e := l 3
    interval_cases q <;> norm_num at hq <;> norm_num at d
    norm_num at e
  have ag : 2 ≤ a+1 := by omega
  have bg : 2 ≤ b+1 := by omega
  have qg := bin.trans lt
  have left (j : ℕ) (e : (1+N/p)%(p^(a+1)) = q^j%(p^(a+1))) : False := by
    have f := act N p q _ _ hp hq bin qg ag bg eq ⟨j,e⟩
    have g := support N p q _ _ p hp hq lt bin ag bg eq (.inl rfl)
    have h := count N p q _ _ p hp hq lt bin ag bg eq (.inl rfl) large
    rcases le_total S.card T.card with st|st
    · exact h S T hd st card A us ss ut tt (g S (f S T hd card ut tt))
    · have c := (mul_comm T.card S.card).trans card
      exact h T S (isFormallyDual_symm hd) st c B ut tt us ss
        (g T (f T S (isFormallyDual_symm hd) c us ss))
  have right (j : ℕ) (e : (1+N/q)%(q^(b+1)) = p^j%(q^(b+1))) : False := by
    have f := act N q p _ _ hq hp qg bin bg ag (eq.trans (mul_comm _ _)) ⟨j,e⟩
    have g := support N p q _ _ q hp hq lt bin ag bg eq (.inr rfl)
    have h := count N p q _ _ q hp hq lt bin ag bg eq (.inr rfl) large
    rcases le_total S.card T.card with st|st
    · exact h S T hd st card A us ss ut tt (g S (f S T hd card ut tt))
    · have c := (mul_comm T.card S.card).trans card
      exact h T S (isFormallyDual_symm hd) st c B ut tt us ss
        (g T (f T S (isFormallyDual_symm hd) c us ss))
  exact ⟨ap,bp,bin,l,r,left,right,sp,tp,sq,tq,os,ot,ss,tt,by rw [ss,mul_one]; exact A,
    by rw [tt,mul_one]; exact B⟩

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
