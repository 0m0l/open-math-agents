import OMAReductions.R_oeis_a053695_R1_H1_R1
import Mathlib

open OMA.S_oeis_a053695

theorem OMA.solution : OMA.R_oeis_a053695_R1_H1_R1.H1 := by
  intro a b ha_le ⟨k, _, hgk⟩ _ hab hmid
  have hlt_k : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self k)
  have ha_pos : 0 < a := by
    rw [← hgk, gap]
    omega
  have ha1 : a = 1 := by omega
  have hp0 : Nat.nth Nat.Prime 0 = 2 := by
    have hc : Nat.count Nat.Prime 2 = 0 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 2)
  have hp1 : Nat.nth Nat.Prime 1 = 3 := by
    have hc : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 3)
  have hp2 : Nat.nth Nat.Prime 2 = 5 := by
    have hc : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← hc]
    exact Nat.nth_count (by norm_num : Nat.Prime 5)
  have hg0 : gap 0 = 1 := by rw [gap, hp1, hp0]
  have hg1 : gap 1 = 2 := by rw [gap, hp2, hp1]
  have hrec1 : IsRecord 1 := by
    intro i hi
    have hi0 : i = 0 := by omega
    rw [hi0, hg0, hg1]
    omega
  by_contra hnot
  exact hmid 2 ⟨1, hrec1, hg1⟩ (by omega) (by omega)
