import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1
import Mathlib

namespace A066023.PrimitiveResidual

/-- The cubic cofactor determines the original candidate modulo
the full complementary factor, before assigning any root labels. -/
theorem exact_lift {n m A L S c : ℤ} (hS : S≠0)
    (hShape : S=A*n^2+L) (hCubic : n*L^3=A^3+c*S)
    (hCarry : m*S+A=L*n^5) :
    A^2*(m+2*n^5)-c=n*S*(2*S-3*L) := by
  have hPower : (A*n^2)^2=(S-L)^2 := by
    rw [show A*n^2=S-L by linarith only [hShape]]
  have hFirst : A^2*m=L*n*(S-2*L)+c := by
    apply mul_left_cancel₀ hS
    linear_combination A^2*hCarry+L*n*hPower+hCubic
  linear_combination hFirst+2*n*hPower

/-- The same lift uses only the small carry difference in the modular
coefficient of the candidate. -/
theorem residual_difference {n m A L S s c : ℤ} (hS : S≠0)
    (hShape : S=A*n^2+L) (hCubic : n*L^3=A^3+c*S)
    (hCarry : m*S+A=L*n^5) (hs : s=A-L) :
    S∣s^2*(m+2*n^5)-c*(n^2+1)^2 := by
  have hLift := exact_lift hS hShape hCubic hCarry
  have hShift : s=A*(n^2+1)-S := by linear_combination hs+hShape
  rw [hShift]
  refine ⟨(n^2+1)^2*n*(2*S-3*L)+(S-2*A*(n^2+1))*(m+2*n^5),?_⟩
  linear_combination (n^2+1)^2*hLift

/-- The two original carry identities imply the input to the lift. -/
theorem lift_from_divisor {n m A L S D s c : ℤ} (hS : S≠0)
    (hShape : S=A*n^2+L) (hCubic : n*L^3=A^3+c*S)
    (hFactor : D*S=n^7+1) (hLeft : D*A+m=n^5) (hs : s=A-L) :
    S∣s^2*(m+2*n^5)-c*(n^2+1)^2 := by
  have hCarry : m*S+A=L*n^5 := by
    linear_combination S*hLeft-A*hFactor+n^5*hShape
  exact residual_difference hS hShape hCubic hCarry hs

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private theorem cyclo_one_mod_three (n : ℤ) : (3:ℤ)∣cyclo n-1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  unfold cyclo
  push_cast
  exact (show ∀ t : ZMod 3, t^6-t^5+t^4-t^3+t^2-t+1-1=0 by decide) n

/-- The original seventh-power divisibility forces every common factor
of the cyclotomic complement and the cubic cofactor to divide 43. -/
theorem shared_cyclotomic_cofactor {n m A L S D c q : ℤ} (hS : S≠0)
    (hPrimitive : IsCoprime A L) (hShape : S=A*n^2+L) (hCubic : n*L^3=A^3+c*S)
    (hFactor : D*S=n^7+1) (hLeft : D*A+m=n^5) (hOriginal : n^7+1∣m^7+1)
    (hq : q∣S) (hqC : q∣c) (hqF : q∣cyclo n) : q∣43 := by
  have hCarry : m*S+A=L*n^5 := by
    linear_combination S*hLeft-A*hFactor+n^5*hShape
  have hLift := exact_lift hS hShape hCubic hCarry
  have hAS : IsCoprime A q := by
    obtain ⟨u,v,h⟩ := hPrimitive
    obtain ⟨r,hr⟩ := hq
    exact ⟨u-v*n^2,v*r,by linear_combination h+v*hShape-v*hr⟩
  have hProd : q∣A^2*(m+2*n^5) := by
    rw [show A^2*(m+2*n^5)=c+n*S*(2*S-3*L) by linarith only [hLift]]
    exact dvd_add hqC (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq n) _)
  have hCo : IsCoprime q (A^2) := (hAS.pow_left (m:=2)).symm
  have hM : q∣m+2*n^5 := hCo.dvd_of_dvd_mul_left hProd
  have hN : q∣n^7+1 := by
    rw [←hFactor]
    exact dvd_mul_of_dvd_right hq D
  have hx : (-2*n^5) ≡ m [ZMOD q] := Int.modEq_iff_dvd.mpr (by
    convert hM using 1
    ring)
  have hn : (-1:ℤ) ≡ n^7 [ZMOD q] := Int.modEq_iff_dvd.mpr (by simpa using hN)
  have hPower : (128:ℤ) ≡ (-2*n^5)^7 [ZMOD q] := by
    have he := (hn.pow 5).mul_left ((-2:ℤ)^7)
    convert he using 1 <;> ring
  have h129 : q∣129 := Int.modEq_zero_iff_dvd.mp
    (((hPower.trans (hx.pow 7)).add_right 1).trans (Int.modEq_zero_iff_dvd.mpr (hN.trans hOriginal)))
  obtain ⟨v,hv⟩ := cyclo_one_mod_three n
  rw [show (43:ℤ)=43*cyclo n-v*129 by linear_combination -43*hv]
  exact dvd_sub (dvd_mul_of_dvd_right hqF 43) (dvd_mul_of_dvd_right h129 v)

end A066023.PrimitiveResidual

namespace A066023.PrimitiveResidual

/-- The seven sextics are homogeneous in the squared carry difference and the cubic cofactor. -/
private def complementNorm (i : Fin 7) (v c : ℤ) : ℤ :=
  match i.val with
  | 0 => 43*v^6 - 55*v^5*c + 71*v^4*c^2 - 83*v^3*c^3 + 29*v^2*c^4 + v*c^5 + c^6
  | 1 => 43*v^6 - 202*v^5*c + 414*v^4*c^2 - 426*v^3*c^3 + 169*v^2*c^4 + 8*v*c^5 + c^6
  | 2 => 43*v^6 - 34*v^5*c + 113*v^4*c^2 - 118*v^3*c^3 + 176*v^2*c^4 + 22*v*c^5 + c^6
  | 3 => 43*v^6 - 76*v^5*c + 106*v^4*c^2 - 48*v^3*c^3 + 15*v^2*c^4 + 8*v*c^5 + c^6
  | 4 => 43*v^6 + v^5*c + 309*v^4*c^2 - 251*v^3*c^3 + 99*v^2*c^4 + v*c^5 + c^6
  | 5 => 729*v^6 - 972*v^5*c + 1296*v^4*c^2 - 783*v^3*c^3 + 162*v^2*c^4 + 15*v*c^5 + c^6
  | _ => 43*v^6 - 174*v^5*c + 456*v^4*c^2 - 321*v^3*c^3 + 36*v^2*c^4 + 15*v*c^5 + c^6

set_option maxHeartbeats 1500000 in
private def cycloWitness (i : Fin 7) (n v c : ℤ) : ℤ :=
  match i.val with
  | 0 => 12*n^4*v^6 - 36*n^4*v^5*c + 60*n^4*v^4*c^2 - 46*n^4*v^3*c^3 + 18*n^4*v^2*c^4 - 4*n^4*v*c^5 -
      20*n^3*v^6 + 12*n^3*v^4*c^2 + 4*n^3*v^3*c^3 + 9*n^3*v^2*c^4 - 13*n^3*v*c^5 + 2*n^3*c^6 - 24*n^2*v^6
      + 20*n^2*v^5*c - 33*n^2*v^4*c^2 + 59*n^2*v^3*c^3 - 41*n^2*v^2*c^4 + 9*n^2*v*c^5 + 2*n^2*c^6 +
      40*n*v^6 - 52*n*v^5*c + 83*n*v^4*c^2 - 81*n*v^3*c^3 + 20*n*v^2*c^4 - 2*n*v*c^5 + 3*n*c^6 + 48*v^6 -
      68*v^5*c + 82*v^4*c^2 - 84*v^3*c^3 + 10*v^2*c^4 + 13*v*c^5 + 2*c^6
  | 1 => 22*n^4*v^6 - 110*n^4*v^5*c + 194*n^4*v^4*c^2 - 132*n^4*v^3*c^3 + 22*n^4*v^2*c^4 - 4*n^4*v*c^5 +
      16*n^3*v^6 - 69*n^3*v^5*c + 107*n^3*v^4*c^2 - 59*n^3*v^3*c^3 + 16*n^3*v^2*c^4 - 15*n^3*v*c^5 +
      2*n^3*c^6 - 4*n^2*v^6 + 8*n^2*v^5*c - 45*n^2*v^4*c^2 + 86*n^2*v^3*c^3 - 65*n^2*v^2*c^4 +
      27*n^2*v*c^5 + 2*n^2*c^6 + 44*n*v^6 - 178*n*v^5*c + 326*n*v^4*c^2 - 299*n*v^3*c^3 + 98*n*v^2*c^4 +
      5*n*v*c^5 + 3*n*c^6 + 43*v^6 - 203*v^5*c + 394*v^4*c^2 - 364*v^3*c^3 + 102*v^2*c^4 + 37*v*c^5 +
      2*c^6
  | 2 => -22*n^4*v^6 - 32*n^4*v^5*c + 6*n^4*v^4*c^2 - 78*n^4*v^3*c^3 - 26*n^4*v^2*c^4 - 4*n^4*v*c^5 +
      2*n^3*v^6 - 5*n^3*v^5*c + 74*n^3*v^4*c^2 - 41*n^3*v^3*c^3 - 31*n^3*v^2*c^4 + 9*n^3*v*c^5 + 2*n^3*c^6
      - 8*n^2*v^6 - 35*n^2*v^5*c + 48*n^2*v^4*c^2 - 7*n^2*v^3*c^3 + 9*n^2*v^2*c^4 + 37*n^2*v*c^5 +
      2*n^2*c^6 + 43*n*v^6 - 32*n*v^5*c + 120*n*v^4*c^2 - 95*n*v^3*c^3 + 126*n*v^2*c^4 + 37*n*v*c^5 +
      3*n*c^6 + 43*v^6 - 42*v^5*c + 116*v^4*c^2 - 92*v^3*c^3 + 163*v^2*c^4 + 49*v*c^5 + 2*c^6
  | 3 => -12*n^4*v^6 - 2*n^4*v^5*c - 16*n^4*v^4*c^2 - 2*n^4*v^3*c^3 - 6*n^4*v^2*c^4 - 4*n^4*v*c^5 -
      10*n^3*v^6 + 28*n^3*v^5*c - 57*n^3*v^4*c^2 + 52*n^3*v^3*c^3 - 21*n^3*v^2*c^4 - n^3*v*c^5 + 2*n^3*c^6
      - 31*n^2*v^4*c^2 + 42*n^2*v^3*c^3 - 31*n^2*v^2*c^4 + 11*n^2*v*c^5 + 2*n^2*c^6 + 43*n*v^6 -
      64*n*v^5*c + 75*n*v^4*c^2 - 8*n*v^3*c^3 - 4*n*v^2*c^4 + 11*n*v*c^5 + 3*n*c^6 + 43*v^6 - 66*v^5*c +
      78*v^4*c^2 - 11*v^3*c^3 - 7*v^2*c^4 + 17*v*c^5 + 2*c^6
  | 4 => -8*n^4*v^6 - 102*n^4*v^5*c + 130*n^4*v^4*c^2 - 114*n^4*v^3*c^3 + 30*n^4*v^2*c^4 - 4*n^4*v*c^5 -
      53*n^3*v^5*c + 26*n^3*v^4*c^2 + 22*n^3*v^3*c^3 + 16*n^3*v^2*c^4 - 17*n^3*v*c^5 + 2*n^3*c^6 -
      48*n^2*v^5*c - 48*n^2*v^4*c^2 + 69*n^2*v^3*c^3 - 44*n^2*v^2*c^4 + 17*n^2*v*c^5 + 2*n^2*c^6 +
      43*n*v^6 - 15*n*v^5*c + 303*n*v^4*c^2 - 213*n*v^3*c^3 + 89*n*v^2*c^4 - 6*n*v*c^5 + 3*n*c^6 + 43*v^6
      - 7*v^5*c + 278*v^4*c^2 - 170*v^3*c^3 + 49*v^2*c^4 + 21*v*c^5 + 2*c^6
  | 5 => -486*n^4*v^5*c + 405*n^4*v^4*c^2 - 162*n^4*v^3*c^3 + 9*n^4*v^2*c^4 - 6*n^4*v*c^5 - 243*n^3*v^5*c
      + 162*n^3*v^4*c^2 + 108*n^3*v^3*c^3 - 36*n^3*v^2*c^4 - 9*n^3*v*c^5 + 2*n^3*c^6 - 243*n^2*v^5*c -
      81*n^2*v^4*c^2 + 216*n^2*v^3*c^3 - 135*n^2*v^2*c^4 + 33*n^2*v*c^5 + 2*n^2*c^6 + 729*n*v^6 -
      972*n*v^5*c + 1215*n*v^4*c^2 - 594*n*v^3*c^3 + 81*n*v^2*c^4 + 18*n*v*c^5 + 3*n*c^6 + 729*v^6 -
      972*v^5*c + 1134*v^4*c^2 - 567*v^3*c^3 + 45*v^2*c^4 + 45*v*c^5 + 2*c^6
  | _ => -4*n^5*v^6 + 47*n^5*v^5*c - 14*n^5*v^4*c^2 - 23*n^5*v^3*c^3 + 8*n^5*v^2*c^4 + 2*n^5*v*c^5 -
      56*n^4*v^5*c + 57*n^4*v^4*c^2 - 22*n^4*v^3*c^3 + 3*n^4*v^2*c^4 - 2*n^4*v*c^5 - 30*n^3*v^5*c -
      25*n^3*v^4*c^2 + 117*n^3*v^3*c^3 - 59*n^3*v^2*c^4 + 3*n^3*v*c^5 + 2*n^3*c^6 - 17*n^2*v^5*c -
      85*n^2*v^4*c^2 + 128*n^2*v^3*c^3 - 83*n^2*v^2*c^4 + 19*n^2*v*c^5 + 2*n^2*c^6 + 43*n*v^6 -
      173*n*v^5*c + 398*n*v^4*c^2 - 187*n*v^3*c^3 - 38*n*v^2*c^4 + 22*n*v*c^5 + 3*n*c^6 + 43*v^6 -
      172*v^5*c + 397*v^4*c^2 - 233*v^3*c^3 - 22*v^2*c^4 + 29*v*c^5 + 2*c^6

set_option maxHeartbeats 1500000 in
private def rootWitness (i : Fin 7) (n v c : ℤ) : ℤ :=
  match i.val with
  | 0 => -6*n^5*v^5 + 18*n^5*v^4*c - 30*n^5*v^3*c^2 + 23*n^5*v^2*c^3 - 9*n^5*v*c^4 + 2*n^5*c^5 +
      16*n^4*v^5 - 21*n^4*v^4*c + 33*n^4*v^3*c^2 - 40*n^4*v^2*c^3 + 16*n^4*v*c^4 - 4*n^3*v^5 +
      16*n^3*v^4*c - 18*n^3*v^3*c^2 + 12*n^3*v^2*c^3 - 4*n^3*v*c^4 - n^3*c^5 - 16*n^2*v^5 + 10*n^2*v^4*c -
      8*n^2*v^3*c^2 + 6*n^2*v^2*c^3 + 3*n^2*v*c^4 - n^2*c^5 - 8*n*v^5 + 24*n*v^4*c - 23*n*v^3*c^2 +
      26*n*v^2*c^3 - 16*n*v*c^4 + n*c^5 + 5*v^5 - 18*v^4*c + 29*v^3*c^2 - 30*v^2*c^3 + 11*v*c^4 + c^5
  | 1 => -11*n^5*v^5 + 55*n^5*v^4*c - 97*n^5*v^3*c^2 + 66*n^5*v^2*c^3 - 11*n^5*v*c^4 + 2*n^5*c^5 +
      3*n^4*v^5 - 26*n^4*v^4*c + 71*n^4*v^3*c^2 - 85*n^4*v^2*c^3 + 36*n^4*v*c^4 - n^3*v^5 + 18*n^3*v^4*c -
      34*n^3*v^3*c^2 + 29*n^3*v^2*c^3 - 13*n^3*v*c^4 - n^3*c^5 - 21*n^2*v^5 + 61*n^2*v^4*c -
      78*n^2*v^3*c^2 + 42*n^2*v^2*c^3 + 2*n^2*v*c^4 - n^2*c^5 + 5*n*v^5 - 6*n*v^4*c - 2*n*v^3*c^2 +
      25*n*v^2*c^3 - 31*n*v*c^4 + n*c^5 - v^5 - 20*v^4*c + 62*v^3*c^2 - 67*v^2*c^3 + 29*v*c^4 + c^5
  | 2 => 11*n^5*v^5 + 16*n^5*v^4*c - 3*n^5*v^3*c^2 + 39*n^5*v^2*c^3 + 13*n^5*v*c^4 + 2*n^5*c^5 -
      12*n^4*v^5 - 8*n^4*v^4*c - 26*n^4*v^3*c^2 - 20*n^4*v^2*c^3 + 22*n^4*v*c^4 + 16*n^3*v^5 +
      25*n^3*v^4*c + 6*n^3*v^3*c^2 + 9*n^3*v^2*c^3 - 17*n^3*v*c^4 - n^3*c^5 - 32*n^2*v^5 + 12*n^2*v^4*c -
      43*n^2*v^3*c^2 + 45*n^2*v^2*c^3 - 6*n^2*v*c^4 - n^2*c^5 + 10*n*v^5 + 4*n*v^4*c - 3*n*v^3*c^2 -
      37*n*v^2*c^3 - 12*n*v*c^4 + n*c^5 - 8*v^5 + 3*v^4*c + 26*v^3*c^2 - 13*v^2*c^3 + 27*v*c^4 + c^5
  | 3 => 6*n^5*v^5 + n^5*v^4*c + 8*n^5*v^3*c^2 + n^5*v^2*c^3 + 3*n^5*v*c^4 + 2*n^5*c^5 - n^4*v^5 -
      12*n^4*v^4*c + 21*n^4*v^3*c^2 - 23*n^4*v^2*c^3 + 8*n^4*v*c^4 - 2*n^3*v^5 + 14*n^3*v^4*c -
      15*n^3*v^3*c^2 + 16*n^3*v^2*c^3 - 5*n^3*v*c^4 - n^3*c^5 - 22*n^2*v^5 + 28*n^2*v^4*c - 35*n^2*v^3*c^2
      + 10*n^2*v^2*c^3 - n^2*v*c^4 - n^2*c^5 + 2*n*v^5 - 3*n*v^4*c + 3*n*v^3*c^2 + 3*n*v^2*c^3 - 6*n*v*c^4
      + n*c^5 + 10*v^5 - 28*v^4*c + 37*v^3*c^2 - 22*v^2*c^3 + 9*v*c^4 + c^5
  | 4 => 4*n^5*v^5 + 51*n^5*v^4*c - 65*n^5*v^3*c^2 + 57*n^5*v^2*c^3 - 15*n^5*v*c^4 + 2*n^5*c^5 - 2*n^4*v^5
      + 3*n^4*v^4*c + 45*n^4*v^3*c^2 - 72*n^4*v^2*c^3 + 28*n^4*v*c^4 + 3*n^3*v^5 + 49*n^3*v^4*c -
      4*n^3*v^3*c^2 + 20*n^3*v^2*c^3 - 7*n^3*v*c^4 - n^3*c^5 - 24*n^2*v^5 - 11*n^2*v^4*c - 50*n^2*v^3*c^2
      + 16*n^2*v^2*c^3 + 4*n^2*v*c^4 - n^2*c^5 - 8*n*v^5 + 25*n*v^4*c - 43*n*v^3*c^2 + 40*n*v^2*c^3 -
      27*n*v*c^4 + n*c^5 - 8*v^5 - 31*v^4*c + 81*v^3*c^2 - 50*v^2*c^3 + 20*v*c^4 + c^5
  | 5 => 162*n^5*v^4*c - 135*n^5*v^3*c^2 + 54*n^5*v^2*c^3 - 3*n^5*v*c^4 + 2*n^5*c^5 - 81*n^4*v^4*c +
      135*n^4*v^3*c^2 - 135*n^4*v^2*c^3 + 33*n^4*v*c^4 + 162*n^3*v^4*c - 81*n^3*v^3*c^2 + 63*n^3*v^2*c^3 -
      15*n^3*v*c^4 - n^3*c^5 - 243*n^2*v^5 + 162*n^2*v^4*c - 189*n^2*v^3*c^2 + 63*n^2*v^2*c^3 - n^2*c^5 +
      81*n*v^4*c - 27*n*v^3*c^2 + 36*n*v^2*c^3 - 27*n*v*c^4 + n*c^5 - 162*v^4*c + 216*v^3*c^2 -
      117*v^2*c^3 + 30*v*c^4 + c^5
  | _ => -4*n^5*v^5 + 47*n^5*v^4*c - 14*n^5*v^3*c^2 - 23*n^5*v^2*c^3 + 8*n^5*v*c^4 + 2*n^5*c^5 - 4*n^4*v^5
      - 9*n^4*v^4*c + 43*n^4*v^3*c^2 - 45*n^4*v^2*c^3 + 11*n^4*v*c^4 - 12*n^3*v^5 + 59*n^3*v^4*c -
      57*n^3*v^3*c^2 + 40*n^3*v^2*c^3 - 9*n^3*v*c^4 - n^3*c^5 - 20*n^2*v^5 + 32*n^2*v^4*c - 94*n^2*v^3*c^2
      + 49*n^2*v^2*c^3 - 2*n^2*v*c^4 - n^2*c^5 - n*v^5 + n*v^4*c + 46*n*v^3*c^2 - 16*n*v^2*c^3 - 7*n*v*c^4
      + n*c^5 + 2*v^5 - 59*v^4*c + 88*v^3*c^2 - 58*v^2*c^3 + 14*v*c^4 + c^5

private def labelledExpression (i : Fin 7) (n v c : ℤ) : ℤ :=
  v*(-(-n)^i.val+2*n^5)-c*(n^2+1)^2

set_option maxHeartbeats 4000000 in
private theorem norm_identity (i : Fin 7) (n v c : ℤ) :
    complementNorm i v c =
      cycloWitness i n v c*cyclo n+rootWitness i n v c*labelledExpression i n v c := by
  fin_cases i <;>
    norm_num [complementNorm,cycloWitness,rootWitness,labelledExpression,cyclo] <;> ring

/-- Every labelled cyclotomic factor of the complement divides its
homogeneous sextic in the carry difference and cubic cofactor. -/
theorem complement_norm_dvd {n m A L S D s c q : ℤ} (hS : S≠0)
    (hShape : S=A*n^2+L) (hCubic : n*L^3=A^3+c*S)
    (hFactor : D*S=n^7+1) (hLeft : D*A+m=n^5) (hs : s=A-L)
    (hq : q∣S) (hqF : q∣cyclo n) (i : Fin 7) (hLabel : q∣m-(-(-n)^i.val)) :
    q∣complementNorm i (s^2) c := by
  have hDiff := hq.trans (lift_from_divisor hS hShape hCubic hFactor hLeft hs)
  have hE : q∣labelledExpression i n (s^2) c := by
    obtain ⟨a, ha⟩ := hDiff
    obtain ⟨b, hb⟩ := hLabel
    exact ⟨a-s^2*b, by unfold labelledExpression; linear_combination ha-s^2*hb⟩
  rw [norm_identity i n]
  exact dvd_add (dvd_mul_of_dvd_right hqF _) (dvd_mul_of_dvd_right hE _)

end A066023.PrimitiveResidual

namespace OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H1_R1

private def shiftG (n m : ℕ) : ℕ := Nat.gcd (n+1) (m+1)

private def shiftU (n m : ℕ) : ℕ := (n+1)/shiftG n m

private def cyclo (x : ℤ) : ℤ := x^6-x^5+x^4-x^3+x^2-x+1

private def divisor (n m p e h : ℕ) : ℕ := shiftG n m*p^e*h

private def complement (n A L : ℕ) : ℕ := A*n^2+L

private structure Chart (n m p e h A L : ℕ) : Prop where
  base : 1 < n
  interiorLower : n < m
  interiorUpper : m < n^3
  prime : p.Prime
  caps : ∀ r j : ℕ, r.Prime → (r:ℤ)^j ∣ cyclo n → (r:ℤ)^j < 2*(n:ℤ)^4
  labelDivides : ((p:ℤ)^e) ∣ cyclo n
  labelLower : shiftU n m*n^3 < p^e
  labelUpper : (p^e)^2 < (shiftU n m)^3*n^7
  contentLower : 7 ≤ h
  secondPositive : 0 < L
  order : L < A
  primitive : A.Coprime L
  height : n*A < L^3
  scaledHeight : h*A < n
  factors : divisor n m p e h*complement n A L = n^7+1
  leftCarry : divisor n m p e h*A+m = n^5
  rightCarry : divisor n m p e h*L = n^2*m+1
  homogeneous : complement n A L ∣ A^7+L^7
  original : n^7+1 ∣ m^7+1

private def remainder (n A L : ℕ) (c : ℤ) : ℤ := (A:ℤ)^2-A*L+(L:ℤ)^2-c*n

private structure Cofactor (n m A L : ℕ) (c : ℤ) : Prop where
  positive : 0 < c
  cubic : c*((A:ℤ)*(n:ℤ)^2+L)=(n:ℤ)*(L:ℤ)^3-(A:ℤ)^3
  height : c*n<(A:ℤ)^2
  content : Int.gcd n c=n.gcd (A^3)
  contentBound : n*n.gcd (A^3)<A^2
  contentExclusion : ¬ n∣A^3
  remainderPositive : 0 < remainder n A L c
  shiftedDivisibility : (shiftG n m:ℤ) ∣ 7*remainder n A L c
  shiftedBound : (shiftG n m:ℤ) ≤ 7*remainder n A L c
  unramified : (shiftG n m).Coprime 7 →
    (shiftG n m:ℤ) ∣ remainder n A L c ∧ (shiftG n m:ℤ) ≤ remainder n A L c

open A066023.PrimitiveResidual

/-- Common content of the cyclotomic complement and the cubic cofactor. -/
private def overlap (n A L : ℕ) (c : ℤ) : ℕ :=
  Int.gcd (A066023.PrimitiveResidual.cyclo n) (Int.gcd (complement n A L:ℤ) c:ℤ)

private structure ResidualData (n m A L : ℕ) (c : ℤ) : Prop where
  lift : (complement n A L:ℤ)∣((A:ℤ)-L)^2*((m:ℤ)+2*(n:ℤ)^5)-c*((n:ℤ)^2+1)^2
  labelled : ∀ (q : ℤ) (i : Fin 7), q∣(complement n A L:ℤ) →
    q∣A066023.PrimitiveResidual.cyclo n → q∣(m:ℤ)-(-(-(n:ℤ))^i.val) →
    q∣complementNorm i (((A:ℤ)-L)^2) c

/-- The high first-carry case with no shared cyclotomic cofactor. -/
def H1 : Prop :=
  ∀ (n m p e h A L : ℕ) (c : ℤ), Chart n m p e h A L → Cofactor n m A L c →
    2*n<A^2 → ResidualData n m A L c → overlap n A L c=1 → False

/-- The only possible positive shared content is exactly 43. -/
def H2 : Prop :=
  ∀ (n m p e h A L : ℕ) (c : ℤ), Chart n m p e h A L → Cofactor n m A L c →
    2*n<A^2 → ResidualData n m A L c → overlap n A L c=43 → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R1_H2_R1.H1 := by
  intro clean exceptional n m p e h A L c hParent hCofactor hHeight
  rcases hParent with ⟨hn,hlo,hhi,hp,hCaps,hLabel,hQL,hQU,hContent,hL,hOrder,hPrim,
    hAheight,hScale,hFactor,hLeft,hRight,hHom,hOriginal⟩
  rcases hCofactor with ⟨hc,hCubic,hCH,hCC,hCB,hCE,hRP,hRD,hRB,hRU⟩
  have hChart : Chart n m p e h A L :=
    ⟨hn,hlo,hhi,hp,hCaps,hLabel,hQL,hQU,hContent,hL,hOrder,hPrim,hAheight,hScale,
      hFactor,hLeft,hRight,hHom,hOriginal⟩
  have hCof : Cofactor n m A L c := ⟨hc,hCubic,hCH,hCC,hCB,hCE,hRP,hRD,hRB,hRU⟩
  let S : ℤ := complement n A L
  let D : ℤ := divisor n m p e h
  have hShape : S=(A:ℤ)*(n:ℤ)^2+L := by
    unfold S complement
    push_cast
    rfl
  have hS : S≠0 := by
    rw [hShape]
    have hL' : 0<(L:ℤ) := by exact_mod_cast hL
    positivity
  have hC : (n:ℤ)*(L:ℤ)^3=(A:ℤ)^3+c*S := by rw [hShape]; linarith only [hCubic]
  have hFactorZ : D*S=(n:ℤ)^7+1 := by
    change (divisor n m p e h:ℤ)*(complement n A L:ℤ)=(n:ℤ)^7+1
    exact_mod_cast hChart.factors
  have hLeftZ : D*(A:ℤ)+m=(n:ℤ)^5 := by
    change (divisor n m p e h:ℤ)*(A:ℤ)+m=(n:ℤ)^5
    exact_mod_cast hChart.leftCarry
  have hOrigZ : (n:ℤ)^7+1∣(m:ℤ)^7+1 := by exact_mod_cast hOriginal
  have hData : ResidualData n m A L c := ⟨
    lift_from_divisor hS hShape hC hFactorZ hLeftZ rfl,
    fun q i hq hF hRoot => complement_norm_dvd hS hShape hC hFactorZ hLeftZ rfl hq hF i hRoot⟩
  let q := overlap n A L c
  have hqF : (q:ℤ)∣A066023.PrimitiveResidual.cyclo n := Int.gcd_dvd_left _ _
  have hqSC : (q:ℤ)∣(Int.gcd S c:ℤ) := Int.gcd_dvd_right _ _
  have hqS : (q:ℤ)∣S := hqSC.trans (Int.gcd_dvd_left _ _)
  have hqc : (q:ℤ)∣c := hqSC.trans (Int.gcd_dvd_right _ _)
  have h43 : q∣43 := by
    exact_mod_cast shared_cyclotomic_cofactor hS hPrim.isCoprime hShape hC hFactorZ
      hLeftZ hOrigZ hqS hqc hqF
  rcases (Nat.dvd_prime (by decide : Nat.Prime 43)).mp h43 with h1|h43
  · exact clean n m p e h A L c hChart hCof hHeight hData h1
  · exact exceptional n m p e h A L c hChart hCof hHeight hData h43

end OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H1_R1
