import OMAReductions.R_mo_501888_R1_H2_R3
import Mathlib

open Finset

private lemma residueSum (n q : ℕ) (e : ℕ → ℕ) :
    (∑ i ∈ range q, 5^(e i) % (4*n^2)) ≡ q [MOD 4] ∧
    (∑ i ∈ range q, 5^(e i) % (4*n^2)) ≡ (∑ i ∈ range q, 5^(e i)) [MOD n^2] := by
  induction q with
  | zero => simp [Nat.ModEq]
  | succ q ih =>
    rw [sum_range_succ,sum_range_succ]
    have h := Nat.mod_modEq (5^(e q)) (4*n^2)
    have h4 := (h.of_dvd (dvd_mul_right 4 (n^2))).trans
      ((show 5 ≡ 1 [MOD 4] by decide).pow (e q))
    rw [one_pow] at h4
    exact ⟨ih.1.add h4,ih.2.add (h.of_dvd (dvd_mul_left _ _))⟩

theorem OMA.solution : OMA.R_mo_501888_R1_H2_R3.H3 := by
  intro n hn orbit q e hq hd
  let S := ∑ i ∈ range q, 5^(e i) % (4*n^2)
  obtain ⟨h4,h⟩ := residueSum n q e
  change S % 4 = q % 4 at h4
  have ds : n^2 ∣ S := Nat.dvd_of_mod_eq_zero (h.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have small : S < q*n^2 := by
    calc
      S < ∑ _ ∈ range q, n^2 :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun i _ => orbit (e i)
      _ = _ := by simp
  obtain ⟨k,hk⟩ := ds
  have kq : k < q := by
    rw [hk,mul_comm (n^2)] at small
    exact lt_of_mul_lt_mul_right small (by omega)
  have parity : (n % 2 = 0 ∧ n^2 % 4 = 0) ∨ (n % 2 = 1 ∧ n^2 % 4 = 1) := by
    have := Nat.mod_lt n (by decide : 0 < 4)
    rw [sq,Nat.mul_mod]
    have c : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases c with c|c|c|c <;> rw [c] <;> omega
  have hmod := congrArg (fun z : ℕ => z % 4) hk
  change S % 4 = n^2*k % 4 at hmod
  rw [Nat.mul_mod] at hmod
  rcases parity with ⟨_,h0⟩|⟨_,h1⟩
  · rw [h0,zero_mul] at hmod
    omega
  · rw [h1,one_mul] at hmod
    have hk1 : k = 1 := by omega
    rw [hk1,mul_one] at hk
    exact ⟨by omega,by omega,hk⟩
