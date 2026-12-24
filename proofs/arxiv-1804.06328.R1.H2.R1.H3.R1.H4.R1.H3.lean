import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
# Equality of sizes for exponent two

Cancel one common prime from both set sizes. The quotients are powers of
the same prime and their ratio in either direction is strictly below two.
-/

namespace Balanced

private lemma tight {q s t x : ℕ} (hq : 3≤q) (hs : 0<s) (hx : 0<x)
    (a : (q-1)*x*t≤q*s) : t<2*s ∧ (s=t → x=1) := by
  have sm := Nat.mul_lt_mul_of_pos_right (show q < 2*(q-1) by omega) hs
  constructor
  · by_contra! h
    have e := Nat.mul_le_mul_right t (Nat.le_mul_of_pos_right (q-1) hx)
    have f := Nat.mul_le_mul_left (q-1) h
    nlinarith
  · rintro rfl
    by_contra h
    have e := Nat.mul_le_mul_right s (Nat.mul_le_mul_left (q-1) (show 2≤x by omega))
    nlinarith

private lemma equal {r u s t m : ℕ} (hr : 0<r) (hu : u.Prime)
    (e : s*t=r^2*u^m) (rs : r∣s) (rt : r∣t)
    (sm : s<2*t) (sm' : t<2*s) : s=t := by
  obtain ⟨w,rfl⟩ := rs
  obtain ⟨v,rfl⟩ := rt
  have prod : w*v=u^m := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<r^2 by positivity)
    rw [← e]
    ring
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hu).mp (show w∣u^m from ⟨v,prod.symm⟩)
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hu).mp
    (show v∣u^m from ⟨w,prod.symm.trans (mul_comm w v)⟩)
  rcases lt_trichotomy j k with h|h|h
  · have H := Nat.pow_le_pow_right hu.pos (show j+1 ≤ k by omega)
    rw [pow_succ,←hj,←hk] at H
    have f : 2*w ≤ v := by nlinarith [hu.two_le]
    nlinarith [Nat.mul_le_mul_left r f]
  · rw [hj,hk,h]
  · have H := Nat.pow_le_pow_right hu.pos (show k+1 ≤ j by omega)
    rw [pow_succ,←hj,←hk] at H
    have f : 2*v ≤ w := by nlinarith [hu.two_le]
    nlinarith [Nat.mul_le_mul_left r f]

theorem solve : ∀ p q a b s t x y : ℕ, p.Prime → q.Prime → p < q →
    0 < s → 0 < t → s*t=p^(a+1)*q^(b+1) →
    0 < x → 0 < y → (q-1)*x*t ≤ q*s → (q-1)*y*s ≤ q*t →
    p∣s → p∣t → q∣s → q∣t → a=1 ∨ b=1 →
    s=t ∧ x=1 ∧ y=1 := by
  intro p q a b s t x y hp hq lt hs ht st hx hy A B ps pt qs qt ab
  have q3 : 3≤q := by have := hp.two_le; omega
  obtain ⟨sm',fx⟩ := tight q3 hs hx A
  obtain ⟨sm,fy⟩ := tight q3 ht hy B
  have h : s=t := by
    rcases ab with rfl|rfl
    · exact equal hp.pos hq st ps pt sm sm'
    · rw [mul_comm (p^(a+1))] at st
      exact equal hq.pos hp st qs qt sm sm'
  exact ⟨h,fx h,fy h.symm⟩

end Balanced

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1.H3 := Balanced.solve
