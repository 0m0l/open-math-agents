import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-!
# An odd prime self-conjugate modulo the cyclic order

Write N = m p^(a+1) with p odd and coprime to m. If some power of p
equals minus one modulo m, the populations of one member of a dual
pair are divisible by p modulo N/p. This implies periodicity.
Compare Malikiosis, arXiv:1704.04183, Theorem 8.3, which treats the
case of exponent one. Joint work with Codex 4e1cd5b1.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma direction {p s t : ℕ} (hp : p.Prime) (ps : p ∣ s*t)
    (sp : 0 < s) (tp : 0 < t) (x y : ℕ) (u : t ∣ s^2*x) (v : s ∣ t^2*y) :
    p*t ∣ s^2*x ∨ p*s ∣ t^2*y := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  have E : i*j=s*t*(x*y) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp tp)
    calc
      _ = (t*i)*(s*j) := by ring
      _ = _ := by rw [← hi,← hj]; ring
  have k : p ∣ i*j := by rw [E]; exact dvd_mul_of_dvd_left ps _
  rw [hi,hj]
  rcases hp.dvd_mul.mp k with a|a
  · left; rw [mul_comm p]; exact Nat.mul_dvd_mul_left t a
  · right; rw [mul_comm p]; exact Nat.mul_dvd_mul_left s a

def H1 : Prop :=
  ∀ (N p m a : ℕ) [NeZero N], p.Prime → ¬ p ∣ m → 2 < p →
    (∃ d : ℕ, m ∣ p^d+1) → N = m * p^(a+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    (∀ y : ZMod N, p*T.card ∣ S.card^2*nu T y) →
    ∀ i : ℕ, p ∣ (S.filter (fun x => x.val % (m*p^a) = i)).card

def H2 : Prop :=
  ∀ (N p m : ℕ) [NeZero N], 1 < p → N=m*p →
    ∀ S : Finset (ZMod N), IsPrimitive S →
    (∀ i : ℕ, p ∣ (S.filter (fun x => x.val % m = i)).card) → False

def H3 : Prop :=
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
        1<a ∧ 1<b ∧ 2<p ∧ (∀ d : ℕ, ¬ q ∣ p^d+1) ∧ (∀ d : ℕ, ¬ p ∣ q^d+1) ∧ p∣S.card ∧ p∣T.card ∧ q∣S.card ∧ q∣T.card ∧
        0 < nu S 1 ∧ 0 < nu T 1 ∧ nu S 1 = 1 ∧ nu T 1 = 1 ∧
        (q-1)*nu S 1*T.card ≤ q*S.card ∧ (q-1)*nu T 1*S.card ≤ q*T.card) →
      False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro pop full other N _ four ns np S T ht hs ht' card nc ds dt us ut info
  refine other N four ns np ?_ S T ht hs ht' card nc ds dt us ut info
  intro p m a hp ne gt e d hd
  have ps : p ∣ S.card*T.card := by
    rw [card,e]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have P := pop N p m a hp ne gt ⟨d,hd⟩ e
  have C := full N p (m*p^a) hp.one_lt (by rw [e,pow_succ,mul_assoc])
  by_cases h : ∀ y, p*T.card ∣ S.card^2*nu T y
  · exact C S hs (P S T ht h)
  push Not at h
  obtain ⟨y,hy⟩ := h
  apply C T ht' (P T S (isFormallyDual_symm ht) ?_)
  intro z
  exact (direction hp ps ht.1.card_pos ht.2.1.card_pos _ _ (dt y).1 (ds z).1).resolve_left hy

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1
