import OMAReductions.R_oeis_a351338_R1_H3_R1

/-!
Amplify the two differences by a positive Pell unit. Scaling the radicand
forces the off-diagonal entries to be even and larger than the requested
bound. The congruence modulo three ensures nonsquareness after scaling.
-/

namespace CubePell

private lemma unit (p q B : ℤ) (hp : 0 < p) (hq : 0 < q)
    (hr : (p*q) % 3 = 2) (hb : 0 ≤ B) :
    ∃ x y : ℤ, B < x ∧ B < y ∧ (x-1) % 2 = 0 ∧ y % 2 = 0 ∧
      x^2 - (p*q)*y^2 = 1 := by
  let c := 6*B+2
  have hc : B < c := by unfold c; omega
  have hc3 : c % 3 = 2 := by unfold c; omega
  have hD : 0 < (p*q)*c^2 := by
    have : 0 < c := by omega
    positivity
  have hn : ¬ IsSquare ((p*q)*c^2) := by
    rintro ⟨z,hz⟩
    have e := congrArg (fun w : ℤ => w % 3) hz
    change (p*q)*c^2 % 3 = z*z % 3 at e
    rw [Int.mul_emod, hr, pow_two, Int.mul_emod c c, hc3, Int.mul_emod z z] at e
    have lo := Int.emod_nonneg z (by decide : (3:ℤ) ≠ 0)
    have hi := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 3)
    interval_cases z % 3 <;> norm_num at e
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare hD hn
  let y := c*a.y
  have yb : B < y := lt_of_lt_of_le hc (by
    unfold y; nlinarith [mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ a.y-1 by omega)])
  have he : a.x^2 - (p*q)*y^2 = 1 := by
    unfold y; linear_combination a.prop
  have yp : y % 2 = 0 := by
    unfold y; rw [Int.mul_emod, show c % 2 = 0 by unfold c; omega]; simp
  have xp : (a.x-1) % 2 = 0 := by
    have e := congrArg (fun w : ℤ => w % 2) he
    change (a.x^2 - p*q*y^2) % 2 = 1 % 2 at e
    rw [Int.sub_emod, pow_two, Int.mul_emod a.x a.x, Int.mul_emod (p*q),
      pow_two y, Int.mul_emod y y, yp] at e
    by_contra hn
    rw [show a.x % 2 = 0 by omega] at e
    norm_num at e
  have xb : B < a.x := by
    have hpq : 1 ≤ p*q := by nlinarith [mul_pos hp hq]
    have : y^2 ≤ (p*q)*y^2 := le_mul_of_one_le_left (sq_nonneg _) hpq
    nlinarith
  exact ⟨a.x,y,xb,yb,xp,yp,he⟩

private lemma large (x y p u v B : ℤ) (hx : B < x) (hy : B < y)
    (hp : 0 < p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : 0 < u+v) (hb : 0 ≤ B) :
    B < x*u+p*y*v := by
  have hpy : B+1 ≤ p*y := by
    have : y ≤ p*y := le_mul_of_one_le_left (by omega) (by omega)
    omega
  have hu' := mul_le_mul_of_nonneg_right (show B+1 ≤ x by omega) hu
  have hv' := mul_le_mul_of_nonneg_right hpy hv
  nlinarith [mul_nonneg hb (show 0 ≤ u+v-1 by omega)]

private lemma parity (x y p u v : ℤ) (hx : (x-1)%2=0) (hy : y%2=0) :
    (x*u+p*y*v-u)%2=0 := by
  rw [show x*u+p*y*v-u=(x-1)*u+y*(p*v) by ring, Int.add_emod,
    Int.mul_emod (x-1), hx, Int.mul_emod y, hy]
  simp

theorem lift_point : OMA.R_oeis_a351338_R1_H3_R1.H1 := by
  intro p q u v B hp hq hr hu hv hs hb
  obtain ⟨x,y,hx,hy,hx2,hy2,he⟩ := unit p q B hp hq hr hb
  refine ⟨x*u+q*y*v,x*v+p*y*u,large x y q u v B hx hy hq hu hv hs hb,
    large x y p v u B hx hy hp hv hu (by omega) hb,
    parity x y q u v hx2 hy2,parity x y p v u hx2 hy2,?_⟩
  linear_combination (p*u^2 - q*v^2)*he

end CubePell

theorem OMA.solution : OMA.R_oeis_a351338_R1_H3_R1.H1 := CubePell.lift_point
