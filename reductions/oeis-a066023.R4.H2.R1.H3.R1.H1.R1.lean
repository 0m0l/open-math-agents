import OMAReductions.R_oeis_a066023_R4_H2_R1_H3_R1
import Mathlib

namespace A066023.FixedLowerOffset

private theorem offset_bounds {a j : ℤ} (hj : 1 ≤ j) (ha : 128*j^3 ≤ a) :
    128 ≤ a ∧ 128*j^2 ≤ a ∧ 128*j ≤ a := by
  have hj2 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hj 2
  have hj3 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hj 3
  have hj23 := mul_le_mul_of_nonneg_left hj (sq_nonneg j)
  have hj13 := mul_le_mul_of_nonneg_right hj2 (show 0 ≤ j by omega)
  exact ⟨by nlinarith only [ha,hj3], by nlinarith only [ha,hj23],
    by nlinarith only [ha,hj13]⟩

private theorem signed_offset {J j : ℤ} (hj : j=|J|) :
    -j ≤ J ∧ J ≤ j ∧ J^2=j^2 ∧ -j^3 ≤ J^3 ∧ J^3 ≤ j^3 := by
  rw [hj]
  refine ⟨neg_abs_le J,le_abs_self J,by simp,?_⟩
  have h := abs_nonneg J
  rcases le_total 0 J with hJ | hJ
  · rw [abs_of_nonneg hJ]
    have hp := pow_nonneg hJ 3
    exact ⟨by omega,le_rfl⟩
  · rw [abs_of_nonpos hJ]
    have hp := pow_nonneg (show 0 ≤ -J by omega) 3
    constructor <;> nlinarith only [hp]

private theorem centers {a J j c : ℤ} (hj : j=|J|) (hj1 : 1 ≤ j)
    (ha : 128*j^3 ≤ a) (hc : c=a^2+J) :
    let x := 2*a^3+3*a*J
    let err := J^2*(3*a^2+4*J)
    0 < x ∧ 0 < err ∧ err < 2*x ∧ 4*c^3=x^2+err := by
  obtain ⟨ha128,haJ2,haJ1⟩ := offset_bounds hj1 ha
  obtain ⟨hJlo,hJhi,hJ2,_,_⟩ := signed_offset hj
  have ha0 : 0 < a := by omega
  have hj2 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hj1 2
  have ha01 : 1 ≤ a := by omega
  have ha12 := mul_le_mul_of_nonneg_right ha01 ha0.le
  have ha23 := mul_le_mul_of_nonneg_right ha01 (sq_nonneg a)
  have hJPos : 0 < J^2 := by nlinarith only [hJ2,hj2]
  have hFactor : 0 < 3*a^2+4*J := by
    nlinarith only [ha12,haJ1,hJlo,ha128]
  have hErrPos : 0 < J^2*(3*a^2+4*J) := mul_pos hJPos hFactor
  have hLo := mul_le_mul_of_nonneg_left hJlo ha0.le
  have hAJ := mul_le_mul_of_nonneg_left (show 6*j ≤ a by omega) ha0.le
  have hUpper := mul_le_mul_of_nonneg_left hJhi (sq_nonneg j)
  have hM2 := mul_le_mul_of_nonneg_left (show 3*j^2 ≤ a by omega) (sq_nonneg a)
  have hM3 : 4*j^3 ≤ a^3 := by nlinarith only [ha,ha12,ha23]
  dsimp only
  refine ⟨?_,hErrPos,?_,?_⟩
  · nlinarith only [hLo,hAJ,ha23,pow_pos ha0 3]
  · rw [hJ2]
    nlinarith only [hUpper,hM2,hM3,hLo,hAJ,ha23,pow_pos ha0 3]
  · rw [hc]
    ring

private theorem lower_center {n c e x err : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (hcn : c ≤ n)
    (he : 0 < e) (hx : 0 < x) (hErr : 0 < err) (hErrHi : err < 2*x)
    (hCube : 4*c^3=x^2+err) (hpos : e^2 < c^3)
    (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : 2*e=x := by
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcn 2) he.le
  have hnE := mul_le_mul_of_nonneg_right hn he.le
  have hprod : n^2*(c^3-e^2)<n^2*e := by
    nlinarith only [hle,hnE,hnorm,show 1≤e by omega]
  have hgap := lt_of_mul_lt_mul_left hprod (sq_nonneg n)
  have hHi : 2*e ≤ x := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ x+1 by omega) (show x+1≤2*e by omega) 2
    nlinarith only [hs,hCube,hErrHi,hpos,hx]
  have hLo : x ≤ 2*e := by
    by_contra! h
    have hdiff := mul_nonneg (show 0≤x-1-2*e by omega) (show 0≤x+1+2*e by omega)
    nlinarith only [hdiff,hCube,hErr,hgap]
  omega

private theorem forbid_large_quotient {a J j H : ℤ} (hj : j=|J|) (hj1 : 1 ≤ j)
    (ha : 128*j^3 ≤ a) (hH : 2 ≤ H)
    (heq : (3*a^2+4*J)*H^2=4*a*H+4*a^3*J^2+6*a*J^3+4) : False := by
  obtain ⟨ha128,haJ2,haJ1⟩ := offset_bounds hj1 ha
  obtain ⟨hJlo,hJhi,hJ2,hJ3lo,hJ3hi⟩ := signed_offset hj
  have ha0 : 0 < a := by omega
  have hH0 : 0 < H := by omega
  have hj0 : 0 < j := by omega
  have hj2 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hj1 2
  have hHmul := mul_nonneg (show 0 ≤ H-2 by omega) hH0.le
  have hLinear := mul_le_mul_of_nonneg_right (show 2*H≤H^2 by nlinarith only [hHmul]) ha0.le
  have hJH := mul_le_mul_of_nonneg_right (show -a ≤ 4*J by omega) (sq_nonneg H)
  have hAJ3lo := mul_le_mul_of_nonneg_left hJ3lo ha0.le
  have hAJ3hi := mul_le_mul_of_nonneg_left hJ3hi ha0.le
  have hbound : (3*a^2-3*a)*H^2≤4*a^3*j^2+6*a*j^3+4 := by
    rw [hJ2] at heq
    nlinarith only [heq,hLinear,hJH,hAJ3hi]
  have hHSq : H^2 < 2*a*j^2 := by
    by_contra! hbad
    have hCoeff : 0 ≤ 3*a^2-3*a := by
      have h := mul_nonneg ha0.le (show 0 ≤ a-1 by omega)
      nlinarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hbad hCoeff
    have hA := mul_le_mul_of_nonneg_right (show j ≤ a by omega) (show 0 ≤ a*j^2 by positivity)
    have hB := mul_le_mul_of_nonneg_right (show 8 ≤ a by omega)
      (show 0 ≤ 2*a^2*j^2 by positivity)
    have hP := mul_le_mul_of_nonneg_left hj2 (sq_nonneg a)
    have hAP := mul_le_mul_of_nonneg_left (show 2 ≤ a by omega) ha0.le
    nlinarith only [hmul,hbound,hA,hB,hP,hAP,ha128]
  have hEight : 8*H < a := by
    by_contra! hbad
    have hpow := pow_le_pow_left₀ ha0.le hbad 2
    have hmul := mul_le_mul_of_nonneg_left haJ2 ha0.le
    nlinarith only [hpow,hmul,hHSq]
  have hByA := mul_lt_mul_of_pos_left hEight ha0
  have hErr3 := mul_le_mul_of_nonneg_left (show 56*j^3 ≤ a by omega) ha0.le
  have hAbsH1 := mul_le_mul_of_nonneg_right hJlo (sq_nonneg H)
  have hAbsH2 := mul_le_mul_of_nonneg_right hJhi (sq_nonneg H)
  have hAbsHSq := mul_lt_mul_of_pos_left hHSq hj0
  have hA16 : 16 < a^2 := by
    have h := mul_le_mul_of_nonneg_left (show 2 ≤ a by omega) ha0.le
    nlinarith only [h,ha128]
  have hrange : -a^2<a^2*(3*H^2-4*a*J^2) ∧ a^2*(3*H^2-4*a*J^2)<a^2 := by
    have hAH := mul_pos ha0 hH0
    constructor <;>
      nlinarith only [heq,hByA,hErr3,hAbsH1,hAbsH2,hAbsHSq,hAJ3lo,hAJ3hi,hA16,hAH]
  have hDown : -1 < 3*H^2-4*a*J^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    nlinarith only [hrange.1]
  have hUp : 3*H^2-4*a*J^2 < 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    nlinarith only [hrange.2]
  have hzero : 3*H^2=4*a*J^2 := by omega
  have hFinal : 12*a*H+2*a*J^3+12=0 := by
    linear_combination -3*heq+(3*a^2+4*J)*hzero
  have hdiv : a ∣ (12:ℤ) := ⟨-(12*H+2*J^3),by linear_combination hFinal⟩
  have hLe := Int.le_of_dvd (by decide : (0:ℤ) < 12) hdiv
  omega

/-- A nonzero prescribed offset from a square excludes the reflected chart
once the square-root parameter exceeds the stated cubic bound. -/
theorem no_large_lower {a J n c e d : ℤ} (hJ : J ≠ 0) (ha : 128*|J|^3 ≤ a)
    (hcEq : c=a^2+J) (hc : 0<c) (hcn : c≤n) (he : 0<e) (hpos : e^2<c^3)
    (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) (hcarry : c*d=n*e-1) : False := by
  have hj1 : 1 ≤ |J| := by
    have hp := abs_pos.mpr hJ
    omega
  have ⟨ha128,_,_⟩ := offset_bounds hj1 ha
  obtain ⟨hx,hErr,hErrHi,hCube⟩ := centers rfl hj1 ha hcEq
  have hform := lower_center (by omega : 1≤n) hc hcn he hx hErr hErrHi hCube hpos hnorm
  have hE : 2*e=a*(2*c+J) := by
    rw [hcEq]
    nlinarith only [hform]
  have hW : 4*(c^3-e^2)=J^2*(3*c+J) := by
    have hSq := congrArg (fun t : ℤ => t^2) hform
    linear_combination hCube-hSq-3*J^2*hcEq
  have hstep : 2*c*d=n*(a*(2*c+J))-2 := by
    linear_combination 2*hcarry+n*hE
  have hterm : a^2*(2*c+J)=2*c^2-J*c-J^2 := by
    linear_combination -(2*c+J)*hcEq
  let H := 2*n*c-J*n-2*a*d
  have hshift : J^2*n+2*a=c*H := by
    dsimp only [H]
    linear_combination a*hstep+n*hterm
  have hn : 0 < n := by omega
  have hj2 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hj1 2
  have hJ2 := (signed_offset (rfl : |J|=|J|)).2.2.1
  have hJN := mul_le_mul_of_nonneg_right (show 1 ≤ J^2 by nlinarith only [hj2,hJ2]) hn.le
  have hH : 2 ≤ H := by
    by_contra! hsmall
    have hProd := mul_le_mul_of_nonneg_left (show H≤1 by omega) hc.le
    nlinarith only [hProd,hshift,hcn,hJN,ha128]
  have hraw : (3*c+J)*(J^2*n)^2+4*a*(2*c+J)*(J^2*n)=
      2*a*(2*c+J)*c^2*J^2+4*J^2 := by
    linear_combination 4*J^2*hnorm-J^2*n^2*hW+J^2*(2*c^2-4*n)*hE
  rw [show J^2*n=c*H-2*a by linarith only [hshift]] at hraw
  have hfactor : c^2*((3*c+J)*H^2-4*a*H-2*a*(2*c+J)*J^2-4)=0 := by
    linear_combination hraw-4*(c+J)*hcEq
  have hcut := (mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero 2 hc.ne')
  rw [hcEq] at hcut
  exact forbid_large_quotient rfl hj1 ha hH (by nlinarith only [hcut])

end A066023.FixedLowerOffset

namespace A066023.ReflectedCarryPivot

/-- Integer floor of the square root of the cubic coefficient. -/
private def cubicFloor (c : ℤ) : ℤ := ((c^3).toNat.sqrt : ℤ)

private theorem cubic_floor_bounds {c : ℤ} (hc : 0 < c) :
    0 ≤ cubicFloor c ∧ (cubicFloor c)^2 ≤ c^3 ∧ c^3 < (cubicFloor c+1)^2 := by
  have hCast : ((c^3).toNat : ℤ) = c^3 := Int.toNat_of_nonneg (by positivity)
  refine ⟨by unfold cubicFloor; positivity, ?_, ?_⟩
  · calc
      (cubicFloor c)^2 ≤ ((c^3).toNat : ℤ) := by
        unfold cubicFloor
        have h : (c^3).toNat.sqrt^2 ≤ (c^3).toNat := Nat.sqrt_le' (c^3).toNat
        exact_mod_cast h
      _ = c^3 := hCast
  · calc
      c^3 = ((c^3).toNat : ℤ) := hCast.symm
      _ < (cubicFloor c+1)^2 := by
        unfold cubicFloor
        exact_mod_cast (show (c^3).toNat < ((c^3).toNat.sqrt+1)^2 by
          simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (c^3).toNat)

/-- The reflected norm bounds the offset below the cubic square root. -/
private theorem offset_bound {n c e : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (he : 0 < e)
    (hBelow : e^2<c^3) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    0 ≤ cubicFloor c-e ∧ (cubicFloor c-e)*n^2 < c^2 := by
  obtain ⟨hR₀,hRLo,hRHi⟩ := cubic_floor_bounds hc
  have hOff : 0 ≤ cubicFloor c-e := by
    by_contra! h
    have hSquare := pow_le_pow_left₀ (show 0≤cubicFloor c+1 by omega)
      (show cubicFloor c+1≤e by omega) 2
    linarith only [hSquare,hRHi,hBelow]
  have hLower : e*(cubicFloor c-e) ≤ c^3-e^2 := by
    have hMargin := mul_nonneg hOff hR₀
    nlinarith only [hMargin,hRLo]
  have hL := mul_le_mul_of_nonneg_left hLower (sq_nonneg n)
  have hR : n^2*(c^3-e^2)<c^2*e := by
    have hCross := mul_le_mul_of_nonneg_right hn he.le
    nlinarith only [hCross,show 1≤e by omega,hNorm]
  have hCancel : (cubicFloor c-e)*n^2*e < c^2*e := by
    nlinarith only [hL,hR]
  exact ⟨hOff,lt_of_mul_lt_mul_right hCancel he.le⟩

/-- Exact closed search window at bases at least `base`. -/
private theorem fixed_coefficient_window {n c e base : ℤ} (hBase : 1 ≤ base) (hLe : base ≤ n)
    (hc : 0 < c) (he : 0 < e) (hBelow : e^2<c^3)
    (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    cubicFloor c-(c^2-1)/base^2 ≤ e ∧ e ≤ cubicFloor c := by
  obtain ⟨hLo,hHi⟩ := offset_bound (hBase.trans hLe) hc he hBelow hNorm
  have hSq := pow_le_pow_left₀ (show 0≤base by omega) hLe 2
  have hL := mul_le_mul_of_nonneg_left hSq hLo
  have hInt : (cubicFloor c-e)*base^2 ≤ c^2-1 := by
    have h := hL.trans_lt hHi
    omega
  have hBound := Int.le_ediv_of_mul_le (show 0<base^2 by
    exact pow_pos (by omega : 0<base) 2) hInt
  omega

/-- At or below the base there is exactly one possible residue, and its
cubic square root is nonintegral. -/
private theorem unique_e_below_base {n c e : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (he : 0 < e)
    (hLe : c ≤ n) (hBelow : e^2<c^3)
    (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    e=cubicFloor c ∧ (cubicFloor c)^2<c^3 := by
  obtain ⟨hLo,hHi⟩ := offset_bound hn hc he hBelow hNorm
  have hSq := pow_le_pow_left₀ hc.le hLe 2
  have hExact : e=cubicFloor c := by
    by_contra! h
    have hPos : 1 ≤ cubicFloor c-e := by omega
    have hh := mul_le_mul_of_nonneg_right hPos (sq_nonneg n)
    nlinarith only [hh,hHi,hSq]
  exact ⟨hExact,hExact ▸ hBelow⟩

private theorem norm_discriminant {n c e : ℤ}
    (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    (n*(c^3-e^2)+e)^2=c^2*(c+(c^3-e^2)*e) := by
  linear_combination (c^3-e^2)*hNorm

/-- The lower-complement chart gives an explicit integral elliptic point. -/
private theorem elliptic_coordinate {n c e d : ℤ} (hn : 0 < n) (hc : 0 < c) (he : 0 < e)
    (hBelow : e^2<c^3) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1)
    (hCarry : c*d=n*e-1) :
    0 < n*c^2-e*d ∧ (n*c^2-e*d)^2=c^3*e-e^3+c ∧
      c*(n*c^2-e*d)=n*(c^3-e^2)+e := by
  have hScale : c*(n*c^2-e*d)=n*(c^3-e^2)+e := by linear_combination -e*hCarry
  have hPos : 0 < n*c^2-e*d := by
    have h : 0 < c*(n*c^2-e*d) := by
      rw [hScale]
      exact add_pos (mul_pos hn (sub_pos.mpr hBelow)) he
    exact pos_of_mul_pos_right h hc.le
  have hSquare : c^2*(n*c^2-e*d)^2=c^2*(c^3*e-e^3+c) := calc
    c^2*(n*c^2-e*d)^2 = (c*(n*c^2-e*d))^2 := by ring
    _ = c^2*(c+(c^3-e^2)*e) := by rw [hScale,norm_discriminant hNorm]
    _ = c^2*(c^3*e-e^3+c) := by ring
  exact ⟨hPos,mul_left_cancel₀ (by positivity : c^2≠0) hSquare,hScale⟩

end A066023.ReflectedCarryPivot

namespace A066023.ReflectedFirstCarry

/-- For a small nonsquare coefficient in the reflected chart, the first
carry brackets the coefficient between consecutive squares. -/
private theorem square_bracket {n A c d e m : ℤ} (hn : 16≤n) (hAlo : n^2<A) (hAhi : A<2*n^2)
    (hc : 0<c) (hCN : c≤n) (hNonsquare : ∀ q : ℤ, c≠q^2)
    (hd : 0<d) (he : 0<e) (hDirection : e^2<c^3)
    (hQuadratic : e=c*n^2-d^2) (hCarry : A*d=(A-n^2)*n^3+m)
    (hm : 0 < m) (hmCap : m < n^3) :
    (A-n^2)^2≤c ∧ c<(A-n^2+1)^2 := by
  let a := A-n^2
  have hn₀ : 0<n := by omega
  have ha : 0<a := sub_pos.mpr hAlo
  have hA₀ : 0<A := (sq_nonneg n).trans_lt hAlo
  have hA : A=n^2+a := by dsimp [a]; ring
  have hAd : A*d=a*n^3+m := hCarry
  have hAdStrict : a*n^3<A*d := by linarith only [hAd,hm]
  have hD : d^2<c*n^2 := by linarith only [hQuadratic,he]
  have haN : a*n<2*d := by
    have hProd : (a*n)*n^2<(2*d)*n^2 := calc
      (a*n)*n^2 = a*n^3 := by ring
      _ < A*d := hAdStrict
      _ < (2*n^2)*d := mul_lt_mul_of_pos_right hAhi hd
      _ = (2*d)*n^2 := by ring
    exact lt_of_mul_lt_mul_right hProd (sq_nonneg n)
  have haSq : a^2<4*c := by
    have hSq := pow_lt_pow_left₀ haN (show 0≤a*n by positivity) (by decide : 2≠0)
    have hProd : a^2*n^2<(4*c)*n^2 := by nlinarith only [hSq,hD]
    exact lt_of_mul_lt_mul_right hProd (sq_nonneg n)
  have haFour : a^2<4*n := by linarith only [haSq,hCN]
  have haTwo : 2*a<n := by
    by_contra! h
    have hh := pow_le_pow_left₀ hn₀.le h 2
    have hScale := mul_nonneg (show 0≤n-16 by omega) hn₀.le
    nlinarith only [hh,haFour,hScale]
  have hLeft : a^2≤c := by
    by_contra! hBad
    have hAdSq := pow_lt_pow_left₀ hAdStrict (show 0≤a*n^3 by positivity) (by decide : 2≠0)
    have hCD := mul_lt_mul_of_pos_left hD (sq_pos_of_pos hA₀)
    have hHeight : a^2*n^4<c*A^2 := by
      have hProd : (a^2*n^4)*n^2<(c*A^2)*n^2 := by nlinarith only [hAdSq,hCD]
      exact lt_of_mul_lt_mul_right hProd (sq_nonneg n)
    have hAC := mul_le_mul_of_nonneg_left hCN (show 0≤2*a by positivity)
    have hAN := mul_le_mul_of_nonneg_right (show 2*a≤n-1 by omega) hn₀.le
    have hMargin : n≤n^2-2*a*c := by nlinarith only [hAC,hAN]
    have hTail : a^2*c<n^3 := by
      have hh₁ := mul_lt_mul_of_pos_right haFour hc
      have hh₂ := mul_le_mul_of_nonneg_left hCN (show 0≤4*n by positivity)
      have hh₃ := mul_le_mul_of_nonneg_right (show 4≤n by omega) (sq_nonneg n)
      nlinarith only [hh₁,hh₂,hh₃]
    have hTop := mul_le_mul_of_nonneg_right (show 1≤a^2-c by omega) (show 0≤n^4 by positivity)
    have hMid := mul_le_mul_of_nonneg_right hMargin (sq_nonneg n)
    rw [hA] at hHeight
    nlinarith only [hTop,hMid,hTail,hHeight]
  have hEBound : e<n^2 := by
    by_contra! h
    have hSquare := pow_le_pow_left₀ (sq_nonneg n) h 2
    have hCubes := pow_le_pow_left₀ hc.le hCN 3
    have hPowers := pow_le_pow_right₀ (show 1≤n by omega) (by decide : 3≤4)
    nlinarith only [hSquare,hDirection,hCubes,hPowers]
  have hdN : d<(a+1)*n := by
    have hProd : d*n^2<((a+1)*n)*n^2 := calc
      d*n^2 ≤ A*d := by nlinarith only [mul_le_mul_of_nonneg_right hAlo.le hd.le]
      _ < ((a+1)*n)*n^2 := by nlinarith only [hAd,hmCap]
    exact lt_of_mul_lt_mul_right hProd (sq_nonneg n)
  have hdSq := pow_lt_pow_left₀ hdN hd.le (by decide : 2≠0)
  have hCNext : c<(a+1)^2+1 := by
    have hProd : c*n^2<((a+1)^2+1)*n^2 := by nlinarith only [hdSq,hQuadratic,hEBound]
    exact lt_of_mul_lt_mul_right hProd (sq_nonneg n)
  change a^2≤c ∧ c<(a+1)^2
  exact ⟨hLeft,lt_of_le_of_ne (by omega) (hNonsquare (a+1))⟩

/-- The chart determines the first carry as the integer floor of the square
root of the second carry. -/
private theorem floor_first_carry {n A c d e m : ℤ} (hn : 16≤n) (hAlo : n^2<A) (hAhi : A<2*n^2)
    (hc : 0<c) (hCN : c≤n) (hNonsquare : ∀ q : ℤ, c≠q^2)
    (hd : 0<d) (he : 0<e) (hDirection : e^2<c^3)
    (hQuadratic : e=c*n^2-d^2) (hCarry : A*d=(A-n^2)*n^3+m)
    (hm : 0 < m) (hmCap : m < n^3) :
    A-n^2=(c.toNat.sqrt : ℤ) := by
  obtain ⟨hLower,hUpper⟩ := square_bracket hn hAlo hAhi hc hCN hNonsquare
    hd he hDirection hQuadratic hCarry hm hmCap
  let a := A-n^2
  let r : ℤ := (c.toNat.sqrt : ℤ)
  have ha : 0<a := sub_pos.mpr hAlo
  have hr : 0≤r := by dsimp [r]; positivity
  have hC : (c.toNat:ℤ)=c := Int.toNat_of_nonneg hc.le
  have hRLo : r^2≤c := calc
    r^2 ≤ (c.toNat:ℤ) := by
      dsimp [r]
      exact_mod_cast (Nat.sqrt_le' c.toNat)
    _ = c := hC
  have hRHi : c<(r+1)^2 := calc
    c = (c.toNat:ℤ) := hC.symm
    _ < (r+1)^2 := by
      dsimp [r]
      exact_mod_cast (show c.toNat < (c.toNat.sqrt+1)^2 by
        simpa only [pow_two,Nat.succ_eq_add_one] using Nat.lt_succ_sqrt c.toNat)
  change a=r
  change a^2≤c at hLower
  change c<(a+1)^2 at hUpper
  by_contra hNe
  rcases lt_or_gt_of_ne hNe with hAR | hRA
  · have hSq := pow_le_pow_left₀ (show 0≤a+1 by omega) (show a+1≤r by omega) 2
    linarith only [hSq,hUpper,hRLo]
  · have hSq := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤a by omega) 2
    linarith only [hSq,hRHi,hLower]

end A066023.ReflectedFirstCarry

namespace A066023.EllipticNearSquare

private theorem upper_gap {n c e : ℤ} (hn : 1 ≤ n) (hc : 0<c) (hCN : c≤n)
    (he : 0<e) (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : e^2-c^3<e := by
  have hCSq := pow_le_pow_left₀ hc.le hCN 2
  have hScale := mul_le_mul_of_nonneg_right hCSq he.le
  have hCross := mul_le_mul_of_nonneg_right hn he.le
  have hBound : n^2*(e^2-c^3)<n^2*e := by nlinarith only [hScale,hCross,hNorm,he]
  exact lt_of_mul_lt_mul_left hBound (sq_nonneg n)

private theorem lower_gap {n c e : ℤ} (hn : 1 ≤ n) (hc : 0<c) (hCN : c≤n)
    (he : 0<e) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : c^3-e^2<e := by
  have hCSq := pow_le_pow_left₀ hc.le hCN 2
  have hScale := mul_le_mul_of_nonneg_right hCSq he.le
  have hCross := mul_le_mul_of_nonneg_right hn he.le
  have hBound : n^2*(c^3-e^2)<n^2*e := by
    nlinarith only [hScale,hCross,hNorm,show 1≤e by omega]
  exact lt_of_mul_lt_mul_left hBound (sq_nonneg n)

private theorem bracket_obstructions {n c e X E : ℤ} (hn : 1 ≤ n) (hc : 0<c) (hCN : c≤n)
    (he : 0<e) (hX : 0<X) (hE : 0<E) (hEHi : E<2*X)
    (hResidual : 4*c^3=X^2+E) :
    (Even X → c^3<e^2 → n^2*(c^3-e^2)=(2*n-c^2)*e+1 → False) ∧
    (Odd X → e^2<c^3 → n^2*(c^3-e^2)=(c^2-2*n)*e+1 → False) := by
  constructor
  · rintro ⟨r,hr⟩ hAbove hNorm
    have hr₀ : 0≤r := by omega
    rw [hr] at hResidual hEHi
    have hLo : r^2<c^3 := by nlinarith only [hResidual,hE]
    have hHi : c^3<r*(r+1) := by nlinarith only [hResidual,hEHi]
    have hR : r<e := by
      by_contra! h
      have hSq := pow_le_pow_left₀ he.le h 2
      linarith only [hSq,hAbove,hLo]
    have hProd := mul_le_mul (show r+1≤e by omega) (show r≤e-1 by omega) hr₀ he.le
    have hGap := upper_gap hn hc hCN he hNorm
    nlinarith only [hHi,hProd,hGap]
  · rintro ⟨r,hr⟩ hBelow hNorm
    have hr₀ : 0≤r := by omega
    rw [hr] at hResidual hEHi
    have hLo : r*(r+1)<c^3 := by nlinarith only [hResidual,hE]
    have hHi : c^3<(r+1)^2 := by nlinarith only [hResidual,hEHi]
    have hR : e≤r := by
      by_contra! h
      have hSq := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤e by omega) 2
      linarith only [hSq,hBelow,hHi]
    have hProd := mul_le_mul hR (show e+1≤r+1 by omega) (show 0≤e+1 by omega) hr₀
    have hGap := lower_gap hn hc hCN he hNorm
    nlinarith only [hLo,hProd,hGap]

/-- Close above a perfect square, parity of the center and offset eliminates
one of the two complement charts for all bases above the coefficient. -/
private theorem above_square {n a j e : ℤ} (hn : 1 ≤ n) (hj : 0<j) (hJA : j^2≤a)
    (hCN : a^2+j≤n) (he : 0<e) :
    (Even (a*j) → (a^2+j)^3<e^2 → n^2*((a^2+j)^3-e^2)=(2*n-(a^2+j)^2)*e+1 → False) ∧
    (Odd (a*j) → e^2<(a^2+j)^3 → n^2*((a^2+j)^3-e^2)=((a^2+j)^2-2*n)*e+1 → False) := by
  let X := 2*a^3+3*a*j
  let E := j^2*(3*a^2+4*j)
  have ha : 0<a := (sq_pos_of_pos hj).trans_le hJA
  have hX : 0<X := by dsimp [X]; positivity
  have hE : 0<E := by dsimp [E]; positivity
  have hEHi : E<2*X := by
    dsimp [E,X]
    have hBound := mul_le_mul_of_nonneg_right hJA (show 0≤3*a^2+4*j by positivity)
    nlinarith only [hBound,show 0<a^3 by positivity,show 0<a*j by positivity]
  have hIdentity : 4*(a^2+j)^3=X^2+E := by dsimp [X,E]; ring
  obtain ⟨hUpper,hLower⟩ := bracket_obstructions hn (show 0<a^2+j by positivity)
    hCN he hX hE hEHi hIdentity
  constructor
  · rintro ⟨u,hu⟩
    apply hUpper
    refine ⟨a^3+3*u,?_⟩
    dsimp [X]
    linear_combination 3*hu
  · rintro ⟨u,hu⟩
    apply hLower
    refine ⟨a^3+3*u+1,?_⟩
    dsimp [X]
    linear_combination 3*hu

/-- The same parity exclusions hold in a corresponding interval just below
a perfect square. -/
private theorem below_square {n a j e : ℤ} (hn : 1 ≤ n) (ha : 6≤a) (hj : 0<j) (hJA : j^2≤a)
    (hCN : a^2-j≤n) (he : 0<e) :
    (Even (a*j) → (a^2-j)^3<e^2 → n^2*((a^2-j)^3-e^2)=(2*n-(a^2-j)^2)*e+1 → False) ∧
    (Odd (a*j) → e^2<(a^2-j)^3 → n^2*((a^2-j)^3-e^2)=((a^2-j)^2-2*n)*e+1 → False) := by
  let X := 2*a^3-3*a*j
  let E := j^2*(3*a^2-4*j)
  have ha₀ : 0<a := by omega
  have hJle : j≤a := by
    have h := mul_nonneg hj.le (show 0≤j-1 by omega)
    nlinarith only [hJA,h]
  have hScale := mul_nonneg (show 0≤a-6 by omega) ha₀.le
  have hJ6 : 6*j≤a^2 := by nlinarith only [hScale,hJle]
  have hAJ := mul_le_mul_of_nonneg_left hJ6 ha₀.le
  have hC : 0<a^2-j := by linarith only [hJ6,hj]
  have hQ : 0<3*a^2-4*j := by linarith only [hJ6,hj]
  have hX : 0<X := by
    dsimp [X]
    nlinarith only [hAJ,show 0<a^3 by positivity]
  have hE : 0<E := by dsimp [E]; positivity
  have hEHi : E<2*X := by
    dsimp [E,X]
    have hBound := mul_le_mul_of_nonneg_right hJA hQ.le
    nlinarith only [hBound,hAJ,show 0<a*j by positivity]
  have hIdentity : 4*(a^2-j)^3=X^2+E := by dsimp [X,E]; ring
  obtain ⟨hUpper,hLower⟩ := bracket_obstructions hn hC hCN he hX hE hEHi hIdentity
  constructor
  · rintro ⟨u,hu⟩
    apply hUpper
    refine ⟨a^3-3*u,?_⟩
    dsimp [X]
    linear_combination -3*hu
  · rintro ⟨u,hu⟩
    apply hLower
    refine ⟨a^3-3*u-2,?_⟩
    dsimp [X]
    linear_combination -3*hu

end A066023.EllipticNearSquare

namespace A066023.EllipticOffsetTwo

private theorem upper_gap {n c e : ℤ} (hc : 0<c) (hCN : c≤n)
    (he : 0<e) (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : e^2-c^3<e := by
  have hCSq := pow_le_pow_left₀ hc.le hCN 2
  have hScale := mul_le_mul_of_nonneg_right hCSq he.le
  have hCross := mul_nonneg (show 0≤n by omega) he.le
  have hBound : n^2*(e^2-c^3)<n^2*e := by nlinarith only [hScale,hCross,hNorm]
  exact lt_of_mul_lt_mul_left hBound (sq_nonneg n)

private theorem lower_gap {n c e : ℤ} (hc : 0<c) (hCN : c≤n)
    (he : 0<e) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : c^3-e^2<e := by
  have hCSq := pow_le_pow_left₀ hc.le hCN 2
  have hScale := mul_le_mul_of_nonneg_right hCSq he.le
  have hCross := mul_le_mul_of_nonneg_right (show 1≤n by omega) he.le
  have hBound : n^2*(c^3-e^2)<n^2*e := by
    nlinarith only [hScale,hCross,hNorm,show 1≤e by omega]
  exact lt_of_mul_lt_mul_left hBound (sq_nonneg n)

private theorem residue_from_bracket {n c e r : ℤ} (hc : 0<c) (hCN : c≤n) (he : 0<e)
    (hr : 0<r) (hLo : r^2<c^3) (hHi : c^3<r*(r+1)) :
    (c^3<e^2 → n^2*(c^3-e^2)=(2*n-c^2)*e+1 → False) ∧
    (e^2<c^3 → n^2*(c^3-e^2)=(c^2-2*n)*e+1 → e=r) := by
  constructor
  · intro hDir hNorm
    have hR : r<e := by
      by_contra! h
      have hSq := pow_le_pow_left₀ he.le h 2
      linarith only [hSq,hDir,hLo]
    have hProd := mul_le_mul (show r+1≤e by omega) (show r≤e-1 by omega) hr.le he.le
    have hGap := upper_gap hc hCN he hNorm
    nlinarith only [hProd,hHi,hGap]
  · intro hDir hNorm
    have hER : e≤r := by
      by_contra! h
      have hSq := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤e by omega) 2
      nlinarith only [hSq,hDir,hHi,hr]
    by_contra hNe
    have hR : e<r := lt_of_le_of_ne hER hNe
    have hProd := mul_le_mul (show e≤r-1 by omega) (show e+1≤r by omega)
      (show 0≤e+1 by omega) (show 0≤r-1 by omega)
    have hGap := lower_gap hc hCN he hNorm
    nlinarith only [hProd,hLo,hGap,hr]

private theorem minus_residue : ∀ n a : ZMod 8,
    n^2*(3*a^2-8)=((a^2-2)^2-2*n)*(a^3-3*a)+1 → a.val%4=1 ∧ n.val%2=1 := by
  decide +kernel

private theorem even_offset_mod_eight : ∀ n a b : ZMod 8, b.val%4=1 →
    n^2*(b^2*(3*a^2+8*b))≠((a^2+2*b)^2-2*n)*(a^3+3*a*b)+1 := by
  decide +kernel

/-- Both charts exclude the signed near-square family `c=a²+2b` when
`4b²≤a`, `c≤n`, and `b` is 1 modulo 4. -/
private theorem even_offset_family {n a b e : ℤ} (hAB : 4*b^2≤a) (hCN : a^2+2*b≤n) (he : 0<e)
    (hResidue : (b : ZMod 8).val%4=1) :
    ((a^2+2*b)^3<e^2 → n^2*((a^2+2*b)^3-e^2)=(2*n-(a^2+2*b)^2)*e+1 → False) ∧
    (e^2<(a^2+2*b)^3 → n^2*((a^2+2*b)^3-e^2)=((a^2+2*b)^2-2*n)*e+1 → False) := by
  let r := a^3+3*a*b
  let w := b^2*(3*a^2+8*b)
  have hb : b≠0 := by
    intro h
    subst b
    norm_num at hResidue
  have hbSq : 0<b^2 := sq_pos_of_ne_zero hb
  have ha : 4≤a := by nlinarith only [hAB,show 1≤b^2 by omega]
  have ha₀ : 0<a := by omega
  have hbLower : -b≤b^2 := by
    by_cases h : 0≤b
    · nlinarith only [sq_nonneg b,h]
    · have hProd := mul_nonneg (show 0≤-b by omega) (show 0≤-b-1 by omega)
      nlinarith only [hProd]
  have hab : 0≤a+4*b := by linarith only [hbLower,hAB]
  have haScale := mul_nonneg (show 0≤a-4 by omega) ha₀.le
  have hc : 0<a^2+2*b := by nlinarith only [hab,haScale,ha₀]
  have hQ : 0<3*a^2+8*b := by nlinarith only [hab,haScale,ha₀]
  have hw : 0<w := by dsimp [w]; positivity
  have hwr : w<r := by
    dsimp [w,r]
    have hBound := mul_le_mul_of_nonneg_right hAB hQ.le
    have hScalar := mul_nonneg hab ha₀.le
    have hGrowth := mul_pos (show 0<a-1 by omega) (sq_pos_of_pos ha₀)
    nlinarith only [hBound,hScalar,hGrowth]
  have hr : 0<r := hw.trans hwr
  have hIdentity : (a^2+2*b)^3-r^2=w := by dsimp [r,w]; ring
  have hLo : r^2<(a^2+2*b)^3 := by linarith only [hIdentity,hw]
  have hHi : (a^2+2*b)^3<r*(r+1) := by nlinarith only [hIdentity,hwr]
  obtain ⟨hUpper,hLower⟩ := residue_from_bracket hc hCN he hr hLo hHi
  refine ⟨hUpper,?_⟩
  intro hDir hNorm
  have hE := hLower hDir hNorm
  rw [hE,hIdentity] at hNorm
  dsimp [r,w] at hNorm
  have hZ := congrArg (fun val : ℤ => (val : ZMod 8)) hNorm
  push_cast at hZ
  exact even_offset_mod_eight _ _ _ hResidue hZ

/-- Just below a square, the same offset excludes the upper chart and
forces the displayed congruences in the lower chart. -/
private theorem minus_two {n a e : ℤ} (ha : 4≤a) (hCN : a^2-2≤n) (he : 0<e) :
    ((a^2-2)^3<e^2 → n^2*((a^2-2)^3-e^2)=(2*n-(a^2-2)^2)*e+1 → False) ∧
    (e^2<(a^2-2)^3 → n^2*((a^2-2)^3-e^2)=((a^2-2)^2-2*n)*e+1 →
      (a : ZMod 8).val%4=1 ∧ (n : ZMod 8).val%2=1) := by
  let r := a^3-3*a
  have ha₀ : 0<a := by omega
  have haSq := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) ha 2
  have hr : 0<r := by
    dsimp [r]
    have h := mul_pos ha₀ (show 0<a^2-3 by nlinarith only [haSq])
    nlinarith only [h]
  have hScale := mul_nonneg (show 0≤a-4 by omega) (sq_nonneg a)
  have hLinear := mul_nonneg (show 0≤a-3 by omega) ha₀.le
  have hIdentity : (a^2-2)^3-r^2=3*a^2-8 := by dsimp [r]; ring
  have hLo : r^2<(a^2-2)^3 := by nlinarith only [hIdentity,haSq]
  have hHi : (a^2-2)^3<r*(r+1) := by
    dsimp [r] at *
    nlinarith only [hIdentity,hScale,hLinear]
  obtain ⟨hUpper,hLower⟩ := residue_from_bracket (show 0<a^2-2 by nlinarith only [haSq])
    hCN he hr hLo hHi
  refine ⟨hUpper,?_⟩
  intro hDir hNorm
  have hE := hLower hDir hNorm
  rw [hE,hIdentity] at hNorm
  dsimp [r] at hNorm
  have hZ := congrArg (fun val : ℤ => (val : ZMod 8)) hNorm
  push_cast at hZ
  exact minus_residue _ _ hZ

end A066023.EllipticOffsetTwo

namespace A066023.NearOne

private theorem lower_gap {n c e : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (hcn : c ≤ n)
    (he : 0 < e) (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : c^3-e^2 < e := by
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcn 2) he.le
  have hnE := mul_le_mul_of_nonneg_right hn he.le
  have hprod : n^2*(c^3-e^2)<n^2*e := by
    nlinarith only [hle, hnE, hnorm, show 1≤e by omega]
  exact lt_of_mul_lt_mul_left hprod (sq_nonneg n)

private theorem centers {a s c : ℤ} (ha : 2 ≤ a) (hs : s=1 ∨ s= -1)
    (hc : c=a^2+s) :
    0<2*a^3+3*s*a ∧ 0<3*a^2+4*s ∧
    3*a^2+4*s<2*(2*a^3+3*s*a) ∧
    4*c^3=(2*a^3+3*s*a)^2+(3*a^2+4*s) := by
  have ha₀ : 0<a := by omega
  have ha2 := mul_nonneg ha₀.le (show 0 ≤ a-2 by omega)
  have ha3 := mul_nonneg (sq_nonneg a) (show 0 ≤ a-2 by omega)
  rcases hs with rfl | rfl
  · refine ⟨by positivity, by positivity, ?_, ?_⟩
    · nlinarith only [ha3, ha]
    · rw [hc]; ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith only [ha, ha2, ha3]
    · nlinarith only [ha, ha2]
    · nlinarith only [ha, ha2, ha3]
    · rw [hc]; ring

private theorem lower_center {n c e x err : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (hcn : c ≤ n)
    (he : 0 < e) (hx : 0 < x) (hErr : 0 < err) (hErrHi : err < 2*x)
    (hCube : 4*c^3=x^2+err) (hpos : e^2 < c^3)
    (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : 2*e=x := by
  have hgap := lower_gap hn hc hcn he hnorm
  have hHi : 2*e ≤ x := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ x+1 by omega) (show x+1≤2*e by omega) 2
    nlinarith only [hs, hCube, hErrHi, hpos, hx]
  have hLo : x ≤ 2*e := by
    by_contra! h
    have hprod := mul_nonneg (show 0≤x-1-2*e by omega) (show 0≤x+1+2*e by omega)
    nlinarith only [hprod, hCube, hErr, hgap]
  omega

private theorem forbid_large_quotient {a s h : ℤ} (ha : 80≤a) (hh : 2≤h)
    (hs : s=1 ∨ s= -1)
    (heq : (3*a^2+4*s)*h^2=4*a*h+4*a^3+6*s*a+4) : False := by
  have ha₀ : 0<a := by omega
  have hh₀ : 0<h := by omega
  have hsLo : -1 ≤ s := by omega
  have hsHi : s≤1 := by omega
  have hsaLo := mul_le_mul_of_nonneg_right hsLo ha₀.le
  have hsaHi := mul_le_mul_of_nonneg_right hsHi ha₀.le
  have hshLo := mul_le_mul_of_nonneg_right hsLo (sq_nonneg h)
  have hshHi := mul_le_mul_of_nonneg_right hsHi (sq_nonneg h)
  have htimes := mul_nonneg (show 0≤h-2 by omega) hh₀.le
  have hlinear := mul_le_mul_of_nonneg_right (show 2*h≤h^2 by nlinarith only [htimes]) ha₀.le
  have hbound : (3*a^2-2*a-4)*h^2≤4*a^3+6*a+4 := by
    nlinarith only [heq,hsaHi,hshLo,hlinear]
  have ha4 := mul_nonneg (show 0≤a-4 by omega) ha₀.le
  have ha3 := mul_nonneg (show 0≤a-4 by omega) (sq_nonneg a)
  have hhSq : h^2<2*a := by
    by_contra! hbad
    have hCoeff : 0≤3*a^2-2*a-4 := by nlinarith only [ha4,ha]
    have hmul := mul_le_mul_of_nonneg_left hbad hCoeff
    nlinarith only [hmul,hbound,ha4,ha3,ha]
  have hFive : 5*h<a := by
    by_contra! hbad
    have hmul := pow_le_pow_left₀ ha₀.le hbad 2
    have ha80 := mul_nonneg (show 0≤a-80 by omega) ha₀.le
    nlinarith only [hmul,ha80,hhSq,ha₀]
  have hmul := mul_lt_mul_of_pos_left hFive ha₀
  have h80 := mul_nonneg (show 0≤a-80 by omega) ha₀.le
  have hrange : -a^2<a^2*(3*h^2-4*a) ∧ a^2*(3*h^2-4*a)<a^2 := by
    have hpos := mul_pos ha₀ hh₀
    constructor <;> nlinarith only [heq,hmul,h80,ha,hsaHi,hsaLo,hshLo,hshHi,hhSq,hpos]
  have hDown : -1<3*h^2-4*a := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    nlinarith only [hrange.1]
  have hUp : 3*h^2-4*a<1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    nlinarith only [hrange.2]
  have hzero : 3*h^2=4*a := by omega
  have hzeroS := congrArg (fun t : ℤ => s*t) hzero
  have hzeroA := congrArg (fun t : ℤ => a^2*t) hzero
  have haH := mul_nonneg ha₀.le (show 0≤h-2 by omega)
  nlinarith only [heq,hzeroS,hzeroA,hsaLo,haH,ha]

/-- The reflected chart excludes both nearest nonsquare coefficients for
all sufficiently large square roots. -/
private theorem no_large_lower {a s n c e d : ℤ} (ha : 80≤a) (hs : s=1 ∨ s= -1)
    (hcEq : c=a^2+s) (hc : 0<c) (hcn : c≤n) (he : 0<e) (hpos : e^2<c^3)
    (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) (hcarry : c*d=n*e-1) : False := by
  obtain ⟨hx,hErr,hErrHi,hCube⟩ := centers (by omega : 2≤a) hs hcEq
  have hform := lower_center (by omega : 1≤n) hc hcn he hx hErr hErrHi hCube hpos hnorm
  have hE : 2*e=a*(2*c+s) := by rw [hcEq]; nlinarith only [hform]
  have hW : 4*(c^3-e^2)=3*c+s := by
    have hSq := congrArg (fun t : ℤ => t^2) hform
    linear_combination hCube-hSq-3*hcEq
  have hSSq : s^2=1 := by rcases hs with rfl | rfl <;> norm_num
  have hstep : 2*c*d=n*(a*(2*c+s))-2 := by
    linear_combination 2*hcarry+n*hE
  have hterm : a^2*(2*c+s)=2*c^2-s*c-1 := by
    rw [show a^2=c-s by omega]
    linear_combination -hSSq
  let h := 2*n*c-s*n-2*a*d
  have hshift : n+2*a=c*h := by
    dsimp [h]
    linear_combination a*hstep+n*hterm
  have hh : 2≤h := by
    by_contra! hsmall
    have hprod := mul_le_mul_of_nonneg_left (show h≤1 by omega) hc.le
    nlinarith only [hprod,hshift,hcn,ha]
  have hraw : (3*c+s)*n^2+4*a*(2*c+s)*n=2*a*(2*c+s)*c^2+4 := by
    linear_combination 4*hnorm-n^2*hW+(2*c^2-4*n)*hE
  rw [show n=c*h-2*a by omega] at hraw
  have hfactor : c^2*((3*c+s)*h^2-4*a*h-2*a*(2*c+s)-4)=0 := by
    linear_combination hraw-4*(c+s)*hcEq-4*hSSq
  have hcut := (mul_eq_zero.mp hfactor).resolve_left (by positivity : c^2≠0)
  rw [hcEq] at hcut
  exact forbid_large_quotient ha hh hs (by nlinarith only [hcut])

private theorem sqrt_bracket {b : ℤ} (hb : 0≤b) :
    0≤Int.sqrt b ∧ (Int.sqrt b)^2≤b ∧ b<(Int.sqrt b+1)^2 := by
  have hCast : (b.toNat : ℤ)=b := Int.toNat_of_nonneg hb
  refine ⟨Int.sqrt_nonneg b, ?_, ?_⟩
  · rw [← hCast, Int.sqrt_natCast]
    exact_mod_cast Nat.sqrt_le' b.toNat
  · rw [← hCast, Int.sqrt_natCast]
    exact_mod_cast (show b.toNat < (b.toNat.sqrt+1)^2 by
      simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt b.toNat)

private theorem lower_floor {n c e : ℤ} (hn : 1≤n) (hc : 0<c) (hcn : c≤n) (he : 0<e)
    (hpos : e^2<c^3) (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    e=Int.sqrt (c^3) := by
  let r := Int.sqrt (c^3)
  obtain ⟨hr,hLo,hHi⟩ := sqrt_bracket (show 0≤c^3 by positivity)
  change 0≤r at hr
  change r^2≤c^3 at hLo
  change c^3<(r+1)^2 at hHi
  have hGap := lower_gap hn hc hcn he hnorm
  have hEh : e≤r := by
    by_contra! h
    have hp := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤e by omega) 2
    linarith only [hp,hHi,hpos]
  have hEl : r≤e := by
    by_contra! h
    have hp := mul_le_mul (show e≤r by omega) (show e+1≤r by omega)
      (show 0≤e+1 by omega) hr
    nlinarith only [hp,hGap,hLo]
  exact le_antisymm hEh hEl

private theorem sqrt_eq_of_scale {c z x k : ℤ} (hc : 0<c)
    (hScale : c*z=x) (hDisc : x^2=c^2*k) : (Int.sqrt k)^2=k := by
  have hMul : c^2*z^2=c^2*k := by rwa [← hScale, mul_pow] at hDisc
  have hS := mul_left_cancel₀ (by positivity : c^2≠0) hMul
  simpa only [pow_two] using (Int.exists_mul_self k).mp ⟨z, by simpa only [pow_two] using hS⟩

private def bisectRoot (x lo hi : ℤ) : ℕ → ℤ
  | 0 => lo
  | k+1 =>
    let m := (lo+hi)/2
    if m^2≤x then bisectRoot x m hi k else bisectRoot x lo m k

private abbrev IsBracket (x r : ℤ) : Prop :=
  0≤r ∧ r^2≤x ∧ x<(r+1)^2

private theorem equals_sqrt {x r : ℤ} (h : IsBracket x r) : r=Int.sqrt x := by
  obtain ⟨hr,hLo,hHi⟩ := h
  have hx := (sq_nonneg r).trans hLo
  obtain ⟨hs,hSL,hSH⟩ := sqrt_bracket hx
  apply le_antisymm
  · by_contra! h
    have hSq := pow_le_pow_left₀ (show 0≤Int.sqrt x+1 by omega)
      (show Int.sqrt x+1≤r by omega) 2
    linarith only [hSq,hLo,hSH]
  · by_contra! h
    have hSq := pow_le_pow_left₀ (show 0≤r+1 by omega) (show r+1≤Int.sqrt x by omega) 2
    linarith only [hSq,hHi,hSL]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem finite_discriminants :
    ∀ (i : Fin 80) (plus : Bool),
      let c : ℤ := (i.val:ℤ)^2+(if plus then 1 else -1)
      let r := bisectRoot (c^3) 0 1048576 21
      let u := c+((r+1)^2-c^3)*(r+1)
      let l := c+(c^3-r^2)*r
      let ru := bisectRoot u 0 1048576 21
      let rl := bisectRoot l 0 1048576 21
      0 < i.val → 0<c →
        IsBracket (c^3) r ∧ IsBracket u ru ∧ IsBracket l rl ∧
        ru^2≠u ∧ (rl^2=l → i.val=2 ∧ plus=true) := by
  decide +kernel

private theorem finite_readback {i : Fin 80} {plus : Bool} {c : ℤ} (hi : 0 < i.val) (hc : 0<c)
    (hcEq : c=(i.val:ℤ)^2+(if plus then 1 else -1)) :
    let r := Int.sqrt (c^3)
    let u := c+((r+1)^2-c^3)*(r+1)
    let l := c+(c^3-r^2)*r
    (Int.sqrt u)^2≠u ∧ ((Int.sqrt l)^2=l → i.val=2 ∧ plus=true) := by
  have hPos : 0<(i.val:ℤ)^2+(if plus then 1 else -1) := by rwa [← hcEq]
  have hTab := finite_discriminants i plus hi hPos
  rw [← hcEq] at hTab
  obtain ⟨hr,hu,hl,huGap,hlGap⟩ := hTab
  rw [equals_sqrt hu] at huGap
  rw [equals_sqrt hl] at hlGap
  rw [equals_sqrt hr] at huGap hlGap
  exact ⟨huGap,hlGap⟩

private theorem bounded {a s c : ℤ} (ha : 1≤a) (haTop : a<80)
    (hs : s=1 ∨ s= -1) (hc : 0<c) (hcEq : c=a^2+s) :
    let r := Int.sqrt (c^3)
    let u := c+((r+1)^2-c^3)*(r+1)
    let l := c+(c^3-r^2)*r
    (Int.sqrt u)^2≠u ∧ ((Int.sqrt l)^2=l → a=2 ∧ s=1) := by
  let i : Fin 80 := ⟨a.toNat, by omega⟩
  have hi : (i.val:ℤ)=a := Int.toNat_of_nonneg (by omega)
  have hiPos : 0 < i.val := by omega
  rcases hs with rfl | rfl
  · have hTable := finite_readback (i := i) (plus := true) hiPos hc (by simp [hi,hcEq])
    refine ⟨hTable.1, ?_⟩
    intro hSq
    have h := (hTable.2 hSq).1
    exact ⟨by omega, rfl⟩
  · have hTable := finite_readback (i := i) (plus := false) hiPos hc (by simp [hi,hcEq])
    refine ⟨hTable.1, ?_⟩
    intro hSq
    cases (hTable.2 hSq).2

/-- The reflected norm has a single possible base and complement shift in
the same nearest-square range. -/
private theorem only_lower {a s n c e d : ℤ} (ha : 1≤a) (hs : s=1 ∨ s= -1)
    (hcEq : c=a^2+s) (hc : 0<c) (hcn : c≤n) (he : 0<e) (hpos : e^2<c^3)
    (hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) (hcarry : c*d=n*e-1) :
    a=2 ∧ s=1 ∧ n=6 ∧ d=13 := by
  by_cases haLarge : 80≤a
  · exact (no_large_lower haLarge hs hcEq hc hcn he hpos hnorm hcarry).elim
  · have hE := lower_floor (by omega) hc hcn he hpos hnorm
    have hScale : c*(n*c^2-e*d)=n*(c^3-e^2)+e := by linear_combination -e*hcarry
    have hDisc : (n*(c^3-e^2)+e)^2=c^2*(c+(c^3-e^2)*e) := by
      linear_combination (c^3-e^2)*hnorm
    have hSq := sqrt_eq_of_scale hc hScale hDisc
    obtain ⟨ha2,hs1⟩ := (bounded ha (by omega) hs hc hcEq).2 (hE ▸ hSq)
    have hc5 : c=5 := by norm_num [ha2,hs1] at hcEq; exact hcEq
    have he11 : e=11 := by
      rw [hc5] at hE
      have hCalc : Int.sqrt ((5:ℤ)^3)=11 := (equals_sqrt (by norm_num [IsBracket] : IsBracket ((5:ℤ)^3) 11)).symm
      rwa [hCalc] at hE
    have hBase : n=6 := by
      rw [hc5,he11] at hnorm
      have hMul : (n-6)*(4*n+46)=0 := by linear_combination hnorm
      have hNe : 4*n+46≠0 := by omega
      have h := (mul_eq_zero.mp hMul).resolve_right hNe
      omega
    have hd13 : d=13 := by rw [hc5,he11,hBase] at hcarry; omega
    exact ⟨ha2,hs1,hBase,hd13⟩

/-- The one reflected norm survivor fails the original seventh-power test. -/
private theorem no_reflected_original {n d D A m : ℤ} (hn : n=6) (hd : d=13)
    (hD : D=n^3-d) (hA : A*D+m=n^5) (hm : n < m) (hTop : m < n^3)
    (hroot : n^7+1∣m^7+1) : False := by
  have hDVal : D=203 := by norm_num [hn,hd] at hD; exact hD
  rw [hDVal,hn] at hA
  norm_num at hA
  have hmVal : m=62 := by
    rw [hn] at hm hTop
    norm_num at hTop
    omega
  rw [hn,hmVal] at hroot
  exact (by decide : ¬ ((6:ℤ)^7+1∣62^7+1)) hroot

end A066023.NearOne

namespace OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H1_R1

private structure Chart (n A L D m : ℕ) : Prop where
  base : 1 < n
  firstLower : n^2 < A
  secondPositive : 0 < L
  primitive : A.Coprime L
  nondivisible : ¬ n∣m
  leftCarry : A*D+m=n^5
  rightCarry : L*D=m*n^2+1
  complementPositive : 0 < D
  complementUpper : D < n^3
  homogeneous : (A*n^2+L)∣A^7+L^7
  intervalLower : n < m
  intervalUpper : m < n^3
  original : (n^7+1)∣(m^7+1)

private structure Near (n A L D : ℕ) (d c e : ℤ) : Prop where
  near : n^3 < 2*D
  carryUpper : A < 2*n^2
  secondUpper : L ≤ A+1
  shiftPositive : 0 < d
  quotientPositive : 0 < c
  remainderPositive : 0 < e
  shift : (D:ℤ)=(n:ℤ)^3-d
  division : (n:ℤ)*d^2+1=c*(D:ℤ)
  quadratic : e=c*(n:ℤ)^2-d^2
  carry : (n:ℤ)*e=c*d+1
  norm : (n:ℤ)^2*(c^3-e^2)=(c^2-2*(n:ℤ))*e+1
  quotientRange : 2*(n:ℤ)<c^2
  normDirection : e^2<c^3
  complementGap : (n:ℤ)^9 < 54*d^7
  firstGap : (n:ℤ)^2 < 54*((A:ℤ)-(n:ℤ)^2+1)^7

open A066023.ReflectedCarryPivot

private structure Coordinate (n : ℕ) (d c e z : ℤ) : Prop where
  expression : z=(n:ℤ)*c^2-e*d
  positive : 0<z
  ellipticCurve : z^2=c^3*e-e^3+c
  recoverBase : c*z=(n:ℤ)*(c^3-e^2)+e

private structure SmallCoefficient (n A : ℕ) (c e : ℤ) : Prop where
  upper : c≤(n:ℤ)
  residue : e=cubicFloor c
  nonsquare : ∀ q : ℤ, c≠q^2
  firstCarry : 16≤n → (A:ℤ)-(n:ℤ)^2=(c.toNat.sqrt : ℤ)
  nearest : ∀ a : ℤ, 1≤a → c≠a^2-1 ∧ c≠a^2+1
  fixedOffset : ∀ a J : ℤ, J ≠ 0 → 128*|J|^3 ≤ a → c ≠ a^2+J
  aboveOdd : ∀ a j : ℤ, 0<j → j^2≤a → Odd (a*j) → c≠a^2+j
  belowOdd : ∀ a j : ℤ, 6≤a → 0<j → j^2≤a → Odd (a*j) → c≠a^2-j
  evenOffset : ∀ a b : ℤ, 4*b^2≤a → (b : ZMod 8).val%4=1 → c≠a^2+2*b
  minusTwoResidue : ∀ a : ℤ, 4≤a → c=a^2-2 → (a : ZMod 8).val%4=1 ∧ (n : ZMod 8).val%2=1

/-- At or below the base, the reflected residue and first carry are square
roots rounded down. Exact near-square exclusions narrow the second carry. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ) (d c e z : ℤ), Chart n A L D m → Near n A L D d c e →
    Coordinate n d c e z → SmallCoefficient n A c e → False

/-- Above the base, an explicit interval retains every reflected residue
and the exact elliptic coordinate. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ) (d c e z : ℤ), Chart n A L D m → Near n A L D d c e →
    Coordinate n d c e z → (n:ℤ)<c →
    cubicFloor c-(c^2-1)/(n:ℤ)^2≤e → e≤cubicFloor c → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1_H3_R1.H1 := by
  intro low high
  unfold OMA.R_oeis_a066023_R4_H2_R1_H3_R1.H1
  intro n A L D m d c e parentChart parentNear
  have chart : Chart n A L D m := by
    cases parentChart
    constructor <;> assumption
  have near : Near n A L D d c e := by
    cases parentNear
    constructor <;> assumption
  have hBase := chart.base
  have hn : 1≤(n:ℤ) := by exact_mod_cast (show 1≤n by omega)
  have hc := near.quotientPositive
  have he := near.remainderPositive
  have hDir := near.normDirection
  have hNorm := near.norm
  have hCarry : c*d=(n:ℤ)*e-1 := by linear_combination -near.carry
  let z := (n:ℤ)*c^2-e*d
  obtain ⟨hz,hCurve,hRecover⟩ := elliptic_coordinate (by omega : 0<(n:ℤ)) hc he hDir hNorm hCarry
  have coordinate : Coordinate n d c e z := ⟨rfl,hz,hCurve,hRecover⟩
  by_cases hCN : c≤(n:ℤ)
  · obtain ⟨hE,_⟩ := unique_e_below_base hn hc he hCN hDir hNorm
    have hNonsquare : ∀ q : ℤ, c≠q^2 := by
      intro q hQ
      let b := |q^3|
      have hb : 0≤b := abs_nonneg _
      have hB : b^2=c^3 := by dsimp [b]; rw [sq_abs,hQ]; ring
      have hEB : e<b := by
        by_contra! h
        have hSq := pow_le_pow_left₀ hb h 2
        linarith only [hB,hSq,hDir]
      have hSq := pow_le_pow_left₀ (show 0≤e+1 by omega) (show e+1≤b by omega) 2
      rw [hE] at hSq
      linarith only [hSq,hB,(cubic_floor_bounds hc).2.2]
    have hAlo : (n:ℤ)^2<(A:ℤ) := by exact_mod_cast chart.firstLower
    have hAhi : (A:ℤ)<2*(n:ℤ)^2 := by exact_mod_cast near.carryUpper
    have hLeft : (A:ℤ)*(D:ℤ)+m=(n:ℤ)^5 := by exact_mod_cast chart.leftCarry
    have hMlo : (n:ℤ)<(m:ℤ) := by exact_mod_cast chart.intervalLower
    have hMhi : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast chart.intervalUpper
    have hRoot : (n:ℤ)^7+1∣(m:ℤ)^7+1 := by exact_mod_cast chart.original
    have hFirst : 16≤n → (A:ℤ)-(n:ℤ)^2=(c.toNat.sqrt : ℤ) := by
      intro hn16
      have hAd : (A:ℤ)*d=((A:ℤ)-(n:ℤ)^2)*(n:ℤ)^3+m := by
        linear_combination -hLeft+(A:ℤ)*near.shift
      exact A066023.ReflectedFirstCarry.floor_first_carry (by exact_mod_cast hn16) hAlo hAhi
        hc hCN hNonsquare near.shiftPositive he hDir near.quadratic hAd (by omega) hMhi
    have hNearest : ∀ a : ℤ, 1≤a → c≠a^2-1 ∧ c≠a^2+1 := by
      intro a ha
      have hExclude (s : ℤ) (hs : s=1 ∨ s= -1) (hC : c=a^2+s) : False := by
        obtain ⟨_,_,hSix,hD⟩ := A066023.NearOne.only_lower ha hs hC hc hCN he hDir hNorm hCarry
        exact A066023.NearOne.no_reflected_original hSix hD near.shift hLeft hMlo hMhi hRoot
      exact ⟨fun h => hExclude (-1) (Or.inr rfl) (by simpa only [sub_eq_add_neg] using h),
        hExclude 1 (Or.inl rfl)⟩
    have hFixed : ∀ a J : ℤ, J ≠ 0 → 128*|J|^3 ≤ a → c ≠ a^2+J := by
      intro a J hJ ha hC
      exact A066023.FixedLowerOffset.no_large_lower hJ ha hC hc hCN he hDir hNorm hCarry
    have hAbove : ∀ a j : ℤ, 0<j → j^2≤a → Odd (a*j) → c≠a^2+j := by
      intro a j hj hAJ hOdd hC
      rw [hC] at hCN hDir hNorm
      exact (A066023.EllipticNearSquare.above_square hn hj hAJ hCN he).2 hOdd hDir hNorm
    have hBelow : ∀ a j : ℤ, 6≤a → 0<j → j^2≤a → Odd (a*j) → c≠a^2-j := by
      intro a j ha hj hAJ hOdd hC
      rw [hC] at hCN hDir hNorm
      exact (A066023.EllipticNearSquare.below_square hn ha hj hAJ hCN he).2 hOdd hDir hNorm
    have hEven : ∀ a b : ℤ, 4*b^2≤a → (b : ZMod 8).val%4=1 → c≠a^2+2*b := by
      intro a b hAB hB hC
      rw [hC] at hCN hDir hNorm
      exact (A066023.EllipticOffsetTwo.even_offset_family hAB hCN he hB).2 hDir hNorm
    have hMinusTwo : ∀ a : ℤ, 4≤a → c=a^2-2 → (a : ZMod 8).val%4=1 ∧ (n : ZMod 8).val%2=1 := by
      intro a ha hC
      rw [hC] at hCN hDir hNorm
      obtain ⟨hA,hN⟩ := (A066023.EllipticOffsetTwo.minus_two ha hCN he).2 hDir hNorm
      exact ⟨hA,by simpa only [Int.cast_natCast] using hN⟩
    exact low n A L D m d c e z chart near coordinate
      ⟨hCN,hE,hNonsquare,hFirst,hNearest,hFixed,hAbove,hBelow,hEven,hMinusTwo⟩
  · obtain ⟨hLo,hHi⟩ := fixed_coefficient_window hn le_rfl hc he hDir hNorm
    exact high n A L D m d c e z chart near coordinate (lt_of_not_ge hCN) hLo hHi

end OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H1_R1
