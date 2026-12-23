import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# The prime two in cyclic formal duality

Write N=m·2^(a+1) with m odd and some power of two congruent to
minus one modulo m. Outside the exceptional case where the group order
has 2-adic valuation two and both sets have even cardinality, at least
one side has every Fourier energy divisible by four. A polynomial
argument then gives a nontrivial translation period.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
open OMA.S_arxiv_1804_06328 OMA.R_arxiv_1804_06328_R1

private lemma direction :
  ∀ (s t m a x y : ℕ), 0<s → 0<t → s*t=m*2^(a+1) → (¬ 2 ∣ m) →
    t ∣ s^2*x → s ∣ t^2*y → (¬ 4*t ∣ s^2*x) → (¬ 4*s ∣ t^2*y) →
    a=1 ∧ 2 ∣ s ∧ 2 ∣ t := by
  intro s t m a x y sp tp e hm tx sy nx ny
  have two : 2 ∣ s*t := by rw [e,pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have ps : 2 ∣ s := by
    by_contra no
    apply ny
    have d := (Nat.prime_two.dvd_mul.mp two).resolve_left no
    have cp : Nat.Coprime 4 s := (Nat.prime_two.coprime_iff_not_dvd.mpr no).pow_left 2
    exact cp.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 2) _) sy
  have pt : 2 ∣ t := by
    by_contra no
    apply nx
    have cp : Nat.Coprime 4 t := (Nat.prime_two.coprime_iff_not_dvd.mpr no).pow_left 2
    exact cp.mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ps 2) _) tx
  refine ⟨?_,ps,pt⟩
  have four : 4 ∣ s*t := Nat.mul_dvd_mul ps pt
  by_cases z : a=0
  · rw [e,z] at four
    omega
  by_contra bad
  have eight : 8 ∣ s*t := by
    rw [e]
    exact dvd_mul_of_dvd_right (pow_dvd_pow 2 (show 3≤a+1 by omega)) _
  obtain ⟨i,hi⟩ := tx
  obtain ⟨j,hj⟩ := sy
  have E : i*j=s*t*(x*y) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos sp tp)
    calc
      _ = (t*i)*(s*j) := by ring
      _ = _ := by rw [← hi,← hj]; ring
  have k : 8 ∣ i*j := by rw [E];exact dvd_mul_of_dvd_left eight _
  have ni : ¬ 4 ∣ i := fun d => nx (by rw [hi,mul_comm 4];exact Nat.mul_dvd_mul_left _ d)
  have nj : ¬ 4 ∣ j := fun d => ny (by rw [hj,mul_comm 4];exact Nat.mul_dvd_mul_left _ d)
  have h : i%8*(j%8)%8=0 := by rw [← Nat.mul_mod];exact Nat.mod_eq_zero_of_dvd k
  have small : ∀ a b : Fin 8, ¬ 4 ∣ a.val → ¬ 4 ∣ b.val → a.val*b.val%8≠0 := by decide
  exact small ⟨i%8,by omega⟩ ⟨j%8,by omega⟩ (by simp only;omega) (by simp only;omega) h


def H1 : Prop :=
  ∀ (N m a : ℕ) [NeZero N], (¬ 2 ∣ m) → N=m*2^(a+1) →
    (∃ d : ℕ, m ∣ 2^d+1) → ∀ S T : Finset (ZMod N), IsFormallyDual S T →
    IsPrimitive S → (∀ y : ZMod N, 4*T.card ∣ S.card^2*nu T y) → False

def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    (∀ p m a : ℕ, p.Prime → ¬ p ∣ m → 2 < p → N=m*p^(a+1) → ∀ d : ℕ, ¬ m ∣ p^d+1) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ m a : ℕ, (¬ 2 ∣ m) → N=m*2^(a+1) → (∃ d : ℕ, m ∣ 2^d+1) →
        a=1 ∧ 2 ∣ S.card ∧ 2 ∣ T.card) →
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

theorem main : H1 → H2 → OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro period other N _ four ns np sc S T hd hs ht card nc ds dt us ut info
  refine other N four ns np sc S T hd hs ht card nc ?_ ds dt us ut info
  intro m a hm e powm
  have P := period N m a hm e powm
  have A : ¬ ∀ y, 4*T.card ∣ S.card^2*nu T y := P S T hd hs
  have B : ¬ ∀ y, 4*S.card ∣ T.card^2*nu S y := P T S (isFormallyDual_symm hd) ht
  push Not at A B
  obtain ⟨x,hx⟩ := A
  obtain ⟨y,hy⟩ := B
  exact direction S.card T.card m a _ _ hd.1.card_pos hd.2.1.card_pos (card.trans e)
    hm (dt x).1 (ds y).1 hx hy

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1
