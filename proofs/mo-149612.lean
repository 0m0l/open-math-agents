import OMAStatements.S_mo_149612

open OMA.S_mo_149612

theorem OMA.solution : type_of% @OMA.S_mo_149612.main := by
  refine ⟨by norm_num [disc], by norm_num [disc], by norm_num [hessian], ?_⟩
  intro p q r s hd e he h
  let A := p^3 + 3*p^2*r - 33*p*r^2 - 113*r^3
  let B := 3*p^2*q + 3*p^2*s + 6*p*q*r - 33*q*r^2 - 66*p*r*s - 339*r^2*s
  let C := 3*p*q^2 + 3*q^2*r + 6*p*q*s - 33*p*s^2 - 66*q*r*s - 339*r*s^2
  let D := q^3 + 3*q^2*s - 33*q*s^2 - 113*s^3
  have hex (x y : ℤ) : A*x^3 + B*x^2*y + C*x*y^2 + D*y^3 =
      e * cubic 2 18 36 (-15) x y := by
    rw [← h x y]
    dsimp [A, B, C, D, cubic]
    ring
  have ha := hex 1 0
  have hb := hex 1 1
  have hc := hex 1 (-1)
  have hd' := hex 0 1
  norm_num [cubic] at ha hb hc hd'
  have hA : A = 2*e := by linarith
  have hB : B = 18*e := by linarith
  have hC : C = 36*e := by linarith
  have he2 : e^2 = 1 := by rcases he with he | he <;> rw [he] <;> norm_num
  have hdet : (p*s-q*r)^2 = 1 := by rcases hd with hd | hd <;> rw [hd] <;> norm_num
  have hid : B^2 - 3*A*C = (p*s-q*r)^2 * (108*p^2 + 918*p*r + 2106*r^2) := by
    dsimp [A, B, C]
    ring
  rw [hA, hB, hC, hdet] at hid
  have hn : 108*p^2 + 918*p*r + 2106*r^2 = 108 := by nlinarith
  have hbound : (4*p+17*r)^2 + 23*r^2 = 16 := by nlinarith
  have hr : r = 0 := by
    by_contra hh
    have hrr : 1 ≤ r^2 := by
      rcases lt_or_gt_of_ne hh with hh | hh
      · have : r ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ r := by omega
        nlinarith
    nlinarith [sq_nonneg (4*p+17*r)]
  subst r
  norm_num at hn
  have hp : p = 1 ∨ p = -1 := by
    have : p^2 = 1 := by linarith
    have : (p-1)*(p+1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with hh | hh <;> omega
  dsimp [A] at hA
  rcases hp with hp | hp <;> rcases he with he | he <;> norm_num [hp, he] at hA
