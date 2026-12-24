import OMAReductions.R_mo_322491_R1_H2_R2
import Mathlib

/-!
# Proof of H2 of `mo-322491.R1.H2.R2`

We prove that eventually `log q(2(k+1)) ≤ 2 log q(2k)`, where `q j` is the `(j+1)`-st prime.
Equivalently `q(2k+2) ≤ q(2k)^2`. Two applications of Bertrand's postulate give
`q(n+2) ≤ 4 q(n)`, and `4 ≤ q(2k)` for `k ≥ 1` upgrades this to `q(2k+2) ≤ q(2k)^2`.
-/

namespace OMA.P_mo_322491_R1_H2_R2_H2

open Filter OMA.S_mo_322491
open scoped Topology

private lemma prime_nth (n : ℕ) : (Nat.nth Nat.Prime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n

private lemma nth_succ_le_of_gt {n p : ℕ} (hp : p.Prime) (hlt : Nat.nth Nat.Prime n < p) :
    Nat.nth Nat.Prime (n + 1) ≤ p := by
  have hcount : n + 1 ≤ Nat.count Nat.Prime p := by
    have h1 : n < Nat.count Nat.Prime p :=
      (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).mpr hlt
    exact Nat.succ_le_of_lt h1
  have hnth : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  calc
    Nat.nth Nat.Prime (n + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) :=
      Nat.nth_monotone Nat.infinite_setOfPred_prime hcount
    _ = p := hnth

private lemma nth_step (n : ℕ) :
    Nat.nth Nat.Prime (n + 2) ≤ 4 * Nat.nth Nat.Prime n := by
  set a := Nat.nth Nat.Prime n with ha
  have ha_prime : a.Prime := prime_nth n
  have ha_ne : a ≠ 0 := ha_prime.ne_zero
  obtain ⟨p, hp, hlt_p, hle_p⟩ := Nat.exists_prime_lt_and_le_two_mul a ha_ne
  have h1 : Nat.nth Nat.Prime (n + 1) ≤ 2 * a :=
    le_trans (nth_succ_le_of_gt hp hlt_p) hle_p
  set b := Nat.nth Nat.Prime (n + 1) with hb
  have hb_prime : b.Prime := prime_nth (n + 1)
  have hb_ne : b ≠ 0 := hb_prime.ne_zero
  obtain ⟨p2, hp2, hlt_p2, hle_p2⟩ := Nat.exists_prime_lt_and_le_two_mul b hb_ne
  have h2 : Nat.nth Nat.Prime (n + 2) ≤ 2 * b := by
    have := nth_succ_le_of_gt (n := n + 1) hp2 hlt_p2
    simpa [Nat.add_assoc] using this.trans hle_p2
  calc
    Nat.nth Nat.Prime (n + 2) ≤ 2 * b := h2
    _ ≤ 2 * (2 * a) := Nat.mul_le_mul_left 2 h1
    _ = 4 * a := by ring

private lemma nth_two_le (n : ℕ) (hn : 2 ≤ n) : 4 ≤ Nat.nth Nat.Prime n := by
  have h : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime n :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime hn
  have h2 : Nat.nth Nat.Prime 2 = 5 := Nat.nth_prime_two_eq_five
  omega

private lemma q_pos (j : ℕ) : 0 < q j := by
  unfold q
  exact_mod_cast (prime_nth j).pos

private lemma q_ge_four (k : ℕ) (hk : 1 ≤ k) : (4 : ℝ) ≤ q (2 * k) := by
  have h : 4 ≤ Nat.nth Nat.Prime (2 * k) := nth_two_le (2 * k) (by omega)
  unfold q
  exact_mod_cast h

private lemma real_log_bound (k : ℕ) (hk : 1 ≤ k) :
    Real.log (q (2 * (k + 1))) ≤ 2 * Real.log (q (2 * k)) := by
  have hnat : Nat.nth Nat.Prime (2 * (k + 1)) ≤ 4 * Nat.nth Nat.Prime (2 * k) := by
    have h := nth_step (2 * k)
    have hidx : 2 * k + 2 = 2 * (k + 1) := by ring
    rwa [hidx] at h
  have hnat' : Nat.nth Nat.Prime (2 * (k + 1)) ≤ (Nat.nth Nat.Prime (2 * k)) ^ 2 := by
    have h4 : 4 ≤ Nat.nth Nat.Prime (2 * k) := nth_two_le (2 * k) (by omega)
    have hmul : 4 * Nat.nth Nat.Prime (2 * k) ≤ (Nat.nth Nat.Prime (2 * k)) * (Nat.nth Nat.Prime (2 * k)) :=
      Nat.mul_le_mul_right _ (by simpa [mul_comm] using h4)
    have hsq : (Nat.nth Nat.Prime (2 * k)) * (Nat.nth Nat.Prime (2 * k)) = (Nat.nth Nat.Prime (2 * k)) ^ 2 := by ring
    omega
  have hreal : q (2 * (k + 1)) ≤ (q (2 * k)) ^ 2 := by
    unfold q at hnat' ⊢
    exact_mod_cast hnat'
  have hy_pos : 0 < q (2 * (k + 1)) := q_pos _
  have hx_pos : 0 < q (2 * k) := q_pos _
  calc
    Real.log (q (2 * (k + 1))) ≤ Real.log ((q (2 * k)) ^ 2) :=
      Real.log_le_log hy_pos hreal
    _ = 2 * Real.log (q (2 * k)) := by
      rw [Real.log_pow]
      norm_num

end OMA.P_mo_322491_R1_H2_R2_H2

theorem OMA.solution : OMA.R_mo_322491_R1_H2_R2.H2 := by
  unfold OMA.R_mo_322491_R1_H2_R2.H2
  rw [Filter.eventually_atTop]
  exact ⟨1, fun k hk => OMA.P_mo_322491_R1_H2_R2_H2.real_log_bound k hk⟩
