import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Cancel the common terms of the cut and bound the remaining edge budget. -/

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n r e b i s m q z P hn hr hi hb hbudget
  dsimp only
  intro hcut
  let c := r*(r-1)-2*i
  let u := c-2*(r-1)
  let D := e-b
  let A := (r-1)*(m*(e+i-b)+2*q*i)
  let M := i*((m-q)*s+q*(2*(r-1)))
  have hr' : 12 ≤ r := by omega
  have hscale : 4*r ≤ 5*(r-2) := by omega
  have hscale' : 4*r ≤ 5*(r-1) := by omega
  have hmul := Nat.mul_le_mul hscale hscale'
  have hmul' := Nat.mul_le_mul hr hr
  have hroom : 2*i ≤ (r-2)*(r-1) := by
    nlinarith only [hmul, hmul', hi]
  have hsize : r*(r-1) = (r-2)*(r-1)+2*(r-1) := by
    have heq : r = (r-2)+2 := by omega
    calc
      r*(r-1) = ((r-2)+2)*(r-1) := congrArg (· * (r-1)) heq
      _ = _ := by ring
  have hsplit : c = u+2*(r-1) := by
    dsimp only [u, c]
    omega
  have he : e = b+D := by dsimp [D]; omega
  have hed : e+i-b = D+i := by dsimp [D]; omega
  change 2*(A-M)+c*(m*b+z) ≤ c*(m*e+q*i) at hcut
  have hshift : 2*A+c*(m*b+z) ≤ c*(m*e+q*i)+2*M := by omega
  have hleft : 2*A+c*(m*b+z) =
      c*(m*b)+2*(r-1)*m*D+2*i*(q*(2*(r-1)))+(c*z+2*i*m*(r-1)) := by
    dsimp only [A]
    rw [hed]
    ring
  have hD : c*m*D = u*m*D+2*(r-1)*m*D := by
    rw [hsplit]
    ring
  have hright : c*(m*e+q*i)+2*M =
      c*(m*b)+2*(r-1)*m*D+2*i*(q*(2*(r-1)))+(u*m*D+c*q*i+2*i*(m-q)*s) := by
    dsimp only [M]
    conv_lhs => rw [he]
    calc
      c*(m*(b+D)+q*i)+2*(i*((m-q)*s+q*(2*(r-1)))) =
          c*(m*b)+c*m*D+c*q*i+2*(i*((m-q)*s+q*(2*(r-1)))) := by ring
      _ = _ := by
        rw [hD]
        ring
  rw [hleft, hright] at hshift
  have hbound : c*z+2*i*m*(r-1) ≤ u*m*D+c*q*i+2*i*(m-q)*s := by omega
  exact hbound.trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left (u*m) hbudget) _) _)
