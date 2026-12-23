import OMAReductions.R_mo_513120_R3
import Mathlib

open OMA.S_mo_513120

theorem OMA.solution : OMA.R_mo_513120_R3.H3 := by
  rintro n p q s w v hp hq ⟨k,rfl⟩ dq h7 lt hs ew ev
  have dk : q ∣ k := (hq.dvd_mul.mp dq).resolve_left fun h =>
    (ne_of_lt lt) ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have kp : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at ew; omega)
  have kq := Nat.le_of_dvd kp dk
  have hsq := Nat.mul_lt_mul_of_pos_right lt hq.pos
  have pk := Nat.mul_le_mul_left p kq
  have key : k*w + s + q = (k-1)*v + k*q := by
    have e : w+p = v+q := by omega
    rw [Nat.sub_mul,one_mul]
    have h := Nat.mul_le_mul_right v (show 1 ≤ k by omega)
    rw [one_mul] at h
    have j := congrArg (fun x : ℕ => k*x) e
    rw [mul_add,mul_add,mul_comm k p] at j
    omega
  have l := Nat.mul_le_mul_right q kq
  have h := Nat.mul_le_mul_right q h7
  exact ⟨k,rfl,kq,by omega,by omega,by omega,by omega,by omega⟩
