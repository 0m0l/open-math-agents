import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
import Mathlib

/-!
# Strict majority of units for three odd primes

The extremal comparison is 128/255 at 3, 5 and 17.
-/
namespace Majority

private lemma product {a b c : ℕ} (u : 3≤a) (v : 5≤b) (w : 17≤c) :
    a*b*c < 2*((a-1)*(b-1)*(c-1)) := by
  have x : 2*a≤3*(a-1) := by omega
  have y : 4*b≤5*(b-1) := by omega
  have z : 16*c≤17*(c-1) := by omega
  have r : 128*(a*b*c) ≤ 255*((a-1)*(b-1)*(c-1)) := by
    convert Nat.mul_le_mul (Nat.mul_le_mul x y) z using 1 <;> ring
  have pos : 0<(a-1)*(b-1)*(c-1) := Nat.mul_pos
    (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

theorem solve : ∀ N p q r l : ℕ, p.Prime → q.Prime → r.Prime → p≠q → p≠r → q<r →
    2<p → 2<q → N=p^(l+2)*q^2*r^2 → 16 < max p r → N<2*N.totient := by
  intro N p q r l hp hq hr pq pr qr op oq en large
  have low (x : ℕ) (hx : x.Prime) (b : 3<x) : 5≤x := by
    have ne : x≠4 := by rintro rfl; exact absurd hx (by decide)
    omega
  have cmp : p*q*r < 2*((p-1)*(q-1)*(r-1)) := by
    rcases lt_or_gt_of_ne pq with c|c
    · exact product op (low _ hq (by omega)) (by omega)
    have h := low _ hp (by omega)
    rcases lt_or_gt_of_ne pr with d|d
    · rw [mul_comm p q,mul_comm (p-1) (q-1)]
      exact product oq h (by omega)
    · rw [mul_comm p q,mul_comm (p-1) (q-1),mul_right_comm q p r,
        mul_right_comm (q-1) (p-1) (r-1)]
      exact product oq (low _ hr (by omega)) (by omega)
  have x := (Nat.coprime_primes hp hq).mpr pq
  have y := (Nat.coprime_primes hp hr).mpr pr
  have z := (Nat.coprime_primes hq hr).mpr qr.ne
  have pos : 0<p^(l+1)*q*r := Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr.pos
  rw [en,Nat.totient_mul ((y.pow _ _).mul_left (z.pow _ _)),Nat.totient_mul (x.pow _ _),
    Nat.totient_prime_pow_succ hp,Nat.totient_prime_pow_succ hq,Nat.totient_prime_pow_succ hr]
  convert Nat.mul_lt_mul_of_pos_left cmp pos using 1 <;> ring
end Majority

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1.H1 := Majority.solve
