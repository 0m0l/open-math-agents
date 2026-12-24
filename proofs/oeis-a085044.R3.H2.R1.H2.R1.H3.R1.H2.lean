import OMAReductions.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
# Solving all three compatibility equations in A085044

Set R = 16N² and J+1 = U = 2N²(1+16N²). Since (2R+1)² = 32U+1,
the choice z = 43T makes both divisions exact. In particular 35 times
43 is one modulo 32. For the division by three, either T is a multiple
of three or U is one modulo three. The first equation follows from
the other two and the identity for (2R+1)².
-/

theorem OMA.solution : OMA.R_oeis_a085044_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro N T b hN hT h
  let R := 16*N^2
  let U := 2*N^2*(1+16*N^2)
  have hR : N < R := by dsimp [R]; nlinarith
  have hU : 2 ≤ U := by
    have hu : 0 < N^2*(1+16*N^2) := by positivity
    dsimp [U]
    linarith
  have id : (2*R+1)^2 = 32*U+1 := by dsimp [R,U]; ring
  have h3 : 280*(4*U)*(43*T) % 3 = T % 3 := by
    by_cases hz : 3 ∣ N
    · have ht3 : 3 ∣ T := by
        have h4 : 3 ∣ 4*T := by rw [h]; exact dvd_mul_of_dvd_left hz b
        omega
      exact (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_right ht3 43) _)).trans (Nat.mod_eq_zero_of_dvd ht3).symm
    · have hu : U % 3 = 1 := by
        have hn : N % 3 = 1 ∨ N % 3 = 2 := by omega
        dsimp [U]
        rcases hn with hn|hn <;>
          rw [Nat.mul_mod, Nat.mul_mod 2, Nat.add_mod, Nat.mul_mod 16, Nat.pow_mod, hn]
      have hq : (280*(4*U)*43) % 3 = 1 := by omega
      rw [← mul_assoc, Nat.mul_mod, hq, one_mul, Nat.mod_mod]
  have lt : T < 280*(4*U)*(43*T) := by nlinarith
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 280*(4*U)*(43*T) = 3*x+T := by
    exact ⟨(280*(4*U)*(43*T)-T)/3, by omega⟩
  have hp : 0 < b := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  let y := (1505*U+47)*b
  have hy : 35*((2*R+1)^2)*(43*T) = 8*N*y+T := by
    dsimp [y]
    rw [id]
    linarith only [h, congrArg (fun t => U*t) h]
  refine ⟨R,U-1,x,y,43*T,hR,by omega,by omega,by unfold y; positivity,by positivity,?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ U)]
  refine ⟨?_, hy, hx⟩
  rw [id] at hy ⊢
  linarith only [hx, congrArg (fun t => (32*U+1)*t) hx, congrArg (fun t => (32*U)*t) hy]
