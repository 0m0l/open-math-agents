import OMAReductions.R_Erdos396_erdos_396_R9_H2_R2
import Mathlib

open Finset

private lemma tp : ∀ L n : ℕ, 2 ^ L ∣ n + 1 → L ≤ (Nat.digits 2 n).sum := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    intro n hdiv
    have h2 : 2 ∣ n + 1 := (Nat.pow_dvd_pow 2 L.succ_pos).trans hdiv
    have hdiv' : 2 ^ L ∣ n / 2 + 1 := by
      rw [pow_succ', show n + 1 = 2 * (n / 2 + 1) by omega] at hdiv
      exact (Nat.mul_dvd_mul_iff_left (by omega)).1 hdiv
    rw [Nat.digits_def' (by omega) (by omega), List.sum_cons]
    have := ih _ hdiv'
    omega

private lemma pf (p : ℕ) [Fact p.Prime] :
    ∀ m : ℕ, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by positivity) (Nat.factorial_ne_zero m), add_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R9_H2_R2.H1 := by
  intro k n hkn hdiv
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum : ∑ i ∈ Finset.range (k + 1), padicValNat 2 (n - i) =
      padicValNat 2 (k + 1).factorial := by
    rw [← pf 2 (k + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hn0 : n - i ≠ 0 := by omega
    have hv := (padicValNat_dvd_iff_le (p := 2) (Nat.factorial_ne_zero _)).1
      ((pow_padicValNat_dvd (p := 2) (n := i + 1)).trans (Nat.dvd_factorial (m := i + 1) (n := k + 1) (by omega) (by omega)))
    have h1 : 2 ^ (padicValNat 2 (i + 1) + 1) ∣ n + 1 := (Nat.pow_dvd_pow 2 (by omega)).trans hdiv
    have h2 := (padicValNat_dvd_iff_le hn0).1 (by simpa using Nat.dvd_sub ((Nat.pow_dvd_pow 2 (Nat.le_succ _)).trans h1) (pow_padicValNat_dvd (p := 2) (n := i + 1)))
    have h3 : ¬ padicValNat 2 (i + 1) + 1 ≤ padicValNat 2 (n - i) := fun h => pow_succ_padicValNat_not_dvd (p := 2) (n := i + 1) (by omega)
      (by simpa [show n + 1 - (n - i) = i + 1 by omega] using Nat.dvd_sub h1 ((padicValNat_dvd_iff_le hn0).2 h))
    omega
  rw [hsum]
  exact (Nat.le_succ _).trans (tp _ n hdiv)
