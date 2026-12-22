import OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1

/-! Shorter proof of the middle-coordinate step in A287616.
   Source: Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035, §4.
   The proof in commit 01cef2623ec uses this isometry. Its inverse equations
   show the new gcd divides twice the old gcd and also the odd w. -/
open private OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score
  OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.rank
  from OMAReductions.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro n u v w ⟨q, prim, hu, hv, hw, hw', bad, exc⟩ lt
  have v3 : v % 3 ≠ 0 := by
    intro h
    have e : (5 * v^2) % 3 = 2 := by omega
    rw [Nat.mul_mod, Nat.pow_mod, h] at e
    norm_num at e
  have mod4 : u % 4 = v % 4 := by omega
  let x := (u+v)/2
  let y := (3*u-v)/2
  have hx : 2*x = u+v := by omega
  have hy : 2*y+v = 3*u := by omega
  have ox : x%2=1 := by omega
  have oy : y%2=1 := by omega
  refine ⟨x,y,w,?_,?_,?_⟩
  · nlinarith only [q, congrArg (· ^ 2) hx, congrArg (· ^ 2) hy, congrArg (v * ·) hy]
  · let d := x.gcd (y.gcd w)
    have ⟨dx,dy,dw⟩ : d ∣ x ∧ d ∣ y ∧ d ∣ w := by
      rw [← Nat.dvd_gcd_iff, ← Nat.dvd_gcd_iff]
    have div : d ∣ (2*u).gcd ((2*v).gcd (2*w)) := by
      refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ (dvd_mul_of_dvd_right dw 2))
      · rw [show 2*u = x+y by omega]
        exact dvd_add dx dy
      · apply (Nat.dvd_add_left dy).mp
        rw [show 2*v+y = 3*x by omega]
        exact dvd_mul_of_dvd_right dx 3
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left, prim, mul_one] at div
    rcases (Nat.dvd_prime Nat.prime_two).mp div with h|h
    · exact h
    · rw [h] at dw
      omega
  · unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.rank
    simp only [add_assoc]
    refine add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ ?_) (by omega)
    unfold OMA.R_OeisA287616_conjecture_R1_H2_R1_H2_R1_H1_R1.score
    simp [ox,oy,hu,hv,hw,hw',bad,mod4]
    split_ifs <;> omega
