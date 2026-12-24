import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
import Mathlib

/-!
# Twice the prime as a lower bound for its cofactor

If q cubed divides N, one side has all its energy values divisible by q squared.
The weight of a nonzero row difference on this side is a multiple of q and
cannot equal q, by the correlation identity.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma split {q i j : ℕ} (hq : q.Prime) (d : q^3 ∣ i*j) :
    q^2 ∣ i ∨ q^2 ∣ j := by
  by_cases e : q ∣ i
  · obtain ⟨k,rfl⟩ := e
    rw [pow_succ',mul_assoc] at d
    have div := Nat.dvd_of_mul_dvd_mul_left hq.pos d
    by_cases h : q ∣ k
    · left;rw [pow_two];exact Nat.mul_dvd_mul_left q h
    · exact Or.inr (hq.prime.pow_dvd_of_dvd_mul_left 2 h div)
  · exact Or.inr ((pow_dvd_pow q (show 2≤3 by decide)).trans
      (hq.prime.pow_dvd_of_dvd_mul_left 3 e d))

private lemma direction {p s t : ℕ} (hp : p.Prime) (ps : p^3 ∣ s*t)
    (sp : 0 < s) (tp : 0 < t) (x y : ℕ) (u : t ∣ s^2*x) (v : s ∣ t^2*y) :
    p^2*t ∣ s^2*x ∨ p^2*s ∣ t^2*y := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  have E : i*j=s*t*(x*y) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp tp)
    calc
      _ = (t*i)*(s*j) := by ring
      _ = _ := by rw [← hi,← hj]; ring
  have k : p^3 ∣ i*j := by rw [E]; exact dvd_mul_of_dvd_left ps _
  rw [hi,hj]
  rcases split hp k with a|a
  · left; rw [mul_comm (p^2)]; exact Nat.mul_dvd_mul_left t a
  · right; rw [mul_comm (p^2)]; exact Nat.mul_dvd_mul_left s a

def H1 : Prop :=
  ∀ (N q m b : ℕ) [NeZero N] [Fact q.Prime], (¬ q ∣ m) → N=m*q^(b+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S →
    (∀ y : ZMod N, q^2*T.card ∣ S.card^2*nu T y) →
    2*q ≤ m

def H2 : Prop :=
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
      False

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro alg other N _ four ns np sc _ S T hd hs ht card nc exc ds dt us ut info
  refine other N four ns np sc ?_ S T hd hs ht card nc exc ds dt us ut info
  intro q m b hq hm hb e
  have : Fact q.Prime := ⟨hq⟩
  have dv : q^3 ∣ S.card*T.card := by
    rw [card,e]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  by_cases h : ∀ y, q^2*T.card ∣ S.card^2*nu T y
  · exact alg N q m b hm e S T hd hs h
  push Not at h
  obtain ⟨x,hx⟩ := h
  apply alg N q m b hm e T S (isFormallyDual_symm hd) ht
  intro y
  exact (direction hq dv hd.1.card_pos hd.2.1.card_pos _ _ (dt x).1 (ds y).1).resolve_left hx

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
