import OMAReductions.R_oeis_a066023_R4_H2_R1_H3_R1
import Mathlib

namespace A066023FarComplement

/-- The Euclidean remainder after division of the cubic complement supplies
an integral second carry at every quotient. -/
theorem euclidean_norm {n D S q r : ℤ} (hn : 0 < n) (hD : 0 < D) (hq : 0 < q)
    (hr : 0 ≤ r) (hdiv : D*S=n^7+1) (hR : q*D+r=n^3) :
    ∃ h e : ℤ, 0 < h ∧ 0 < e ∧ h*D=n*r^2+1 ∧ q*r^2=h*n^2-e ∧
      n*e=h*r+q ∧ n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3 := by
  let h := S-n*(q^2*D+2*q*r)
  let e := h*n^2-q*r^2
  have hD' : h*D=n*r^2+1 := by
    dsimp only [h]
    linear_combination hdiv-n*(q*D+r+n^3)*hR
  have hh : 0 < h := by
    by_contra! hh
    have hnonpos := mul_nonpos_of_nonpos_of_nonneg hh hD.le
    have hr2 := mul_nonneg hn.le (sq_nonneg r)
    linarith only [hD',hnonpos,hr2]
  have hc : n*e=h*r+q := by
    dsimp only [e]
    linear_combination q*hD'-h*hR
  have he : 0 < e := by
    by_contra! he
    have hp := mul_nonpos_of_nonneg_of_nonpos hn.le he
    have hp' := mul_nonneg hh.le hr
    linarith only [hc,hq,hp,hp']
  have hquad : q*r^2=h*n^2-e := by dsimp only [e]; ring
  have hnorm : n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3 := by
    calc
      n^2*(h^3-q*e^2) = h^2*e+q*(h*r)^2-q*(n*e)^2 := by
        linear_combination -(h^2)*hquad
      _ = (h^2-2*q^2*n)*e+q^3 := by
        rw [show h*r=n*e-q by linarith only [hc]]
        ring
  exact ⟨h,e,hh,he,hD',hquad,hc,hnorm⟩

private theorem small_cofactor_height {n q r h e : ℤ} (hn : 0 < n) (hq : 1 ≤ q)
    (hh : 0 < h) (he : 0 < e)
    (hquad : q*r^2=h*n^2-e) (hc : n*e=h*r+q)
    (hnorm : n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3)
    (hnq : 20*q ≤ n) (hsmall : h^2 ≤ q^2*n) : 9*n^2 < 40*q^3*h^3 := by
  have hq0 : 0 < q := by omega
  have hn2 : 0 < n^2 := by positivity
  have he1 : 1 ≤ e := by omega
  have hnq' : q < n := by omega
  have hcoef : 0 < q^2*n := by positivity
  have hcoefE := mul_le_mul_of_nonneg_left he1 hcoef.le
  have hcofNeg := mul_le_mul_of_nonneg_right hsmall he.le
  have hqH := mul_lt_mul_of_pos_left hnq' (pow_pos hq0 2)
  have hnormNeg : n^2*(h^3-q*e^2) < 0 := by
    nlinarith only [hnorm,hcoefE,hcofNeg,hqH]
  have hneg : h^3-q*e^2 < 0 := by
    by_contra! h
    exact (not_le_of_gt hnormNeg) (mul_nonneg hn2.le h)
  have hprod := mul_le_mul_of_nonneg_left (show 1 ≤ q*e^2-h^3 by omega) hn2.le
  have hsqHe : 0 < h^2*e := by positivity
  have hq3 : 0 < q^3 := by positivity
  have hNlt : n < 2*q^2*e := by
    apply lt_of_mul_lt_mul_left _ hn.le
    nlinarith only [hprod,hnorm,hsqHe,hq3]
  have hNE := mul_le_mul_of_nonneg_left he1 hn.le
  have hhr : 19*(n*e) ≤ 20*(h*r) := by
    nlinarith only [hc,hnq,hNE]
  have hNE0 : 0 ≤ 19*(n*e) := by positivity
  have hHR := pow_le_pow_left₀ hNE0 hhr 2
  have hHRq := mul_le_mul_of_nonneg_left hHR hq0.le
  have hR2 := mul_lt_mul_of_pos_left (show q*r^2 < h*n^2 by linarith only [hquad,he])
    (pow_pos hh 2)
  have hsmallE : 9*(q*e^2) < 10*h^3 := by
    apply lt_of_mul_lt_mul_right _ hn2.le
    have hterm : 0 ≤ q*e^2*n^2 := by positivity
    nlinarith only [hHRq,hR2,hterm]
  have hNlt2 := pow_lt_pow_left₀ hNlt hn.le (by decide : 2 ≠ 0)
  have hEpart := mul_lt_mul_of_pos_left hsmallE (show 0 < 4*q^3 by positivity)
  nlinarith only [hNlt2,hEpart]

/-- A small Euclidean cofactor bounds the base in terms of the quotient. -/
theorem euclidean_cofactor_large {n q r h e : ℤ} (hn : 0 < n) (hq : 1 ≤ q)
    (hh : 0 < h) (he : 0 < e)
    (hquad : q*r^2=h*n^2-e) (hc : n*e=h*r+q)
    (hnorm : n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3)
    (hSize : 20*q^12 ≤ n) : q^2*n < h^2 := by
  by_contra! hsmall
  have hq0 : 0 < q := by omega
  have hq11 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hq 11
  have hqPow := mul_le_mul_of_nonneg_left hq11 hq0.le
  have hnq : 20*q ≤ n := by nlinarith only [hqPow,hSize]
  have hN2 := small_cofactor_height hn hq hh he hquad hc hnorm hnq hsmall
  have hN2sq := pow_lt_pow_left₀ hN2 (show 0 ≤ 9*n^2 by positivity) (by decide : 2 ≠ 0)
  have hSix := pow_le_pow_left₀ (sq_nonneg h) hsmall 3
  have hSixQ := mul_le_mul_of_nonneg_left hSix (show 0 ≤ 1600*q^6 by positivity)
  have hSizeN := mul_le_mul_of_nonneg_right hSize (show 0 ≤ n^3 by positivity)
  have hprod2 : 0 < q^12*n^3 := by positivity
  nlinarith only [hN2sq,hSixQ,hSizeN,hprod2]

private theorem n_cube_lt_complement {n D q r : ℤ} (hD : 0 < D) (hq : 2 ≤ q)
    (hRlt : r < D) (hR : q*D+r=n^3) : 2*n^3 < 3*q*D := by
  have hQstep := mul_le_mul_of_nonneg_right (show 2*(q+1) ≤ 3*q by omega) hD.le
  nlinarith only [hR,hRlt,hQstep]

private theorem scaled_square {n r : ℤ} (hn : 20 ≤ n) (hr : 1 ≤ r) :
    20*(n*r^2+1) ≤ 21*n*r^2 := by
  have hr2 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hr 2
  have hnr2 := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ n by omega)
  nlinarith only [hn,hnr2]

private theorem large_cofactor_gap {n D q r h : ℤ} (hn20 : 20 ≤ n) (hD : 0 < D) (hq : 2 ≤ q)
    (hr : 0 ≤ r) (hRlt : r < D) (hR : q*D+r=n^3)
    (hD' : h*D=n*r^2+1) (hBig : q^2*n < h^2) : 2*n^5 < 5*r^4 := by
  have hn0 : 0 < n := by omega
  have hNC := n_cube_lt_complement hD hq hRlt hR
  have hNpow := pow_lt_pow_left₀ hNC (show 0 ≤ 2*n^3 by positivity) (by decide : 2 ≠ 0)
  have hN7 := mul_lt_mul_of_pos_left hNpow hn0
  have hQlt := mul_lt_mul_of_pos_right hBig (pow_pos hD 2)
  have hD2 := congrArg (fun z : ℤ => z^2) hD'
  have hpower : 4*n^7 < 9*(n*r^2+1)^2 := by
    nlinarith only [hN7,hQlt,hD2]
  have hr1 : 1 ≤ r := by
    by_contra! hr0
    have hrzero : r=0 := by omega
    rw [hrzero] at hpower
    have hp := pow_le_pow_left₀ (show (0:ℤ) ≤ 2 by decide) (show 2 ≤ n by omega) 7
    norm_num at hpower hp
    omega
  have hCompare := scaled_square hn20 hr1
  have hNonneg : 0 ≤ 20*(n*r^2+1) := by positivity
  have hCompareSq := pow_le_pow_left₀ hNonneg hCompare 2
  have hScale : 0 < n^2 := by positivity
  apply lt_of_mul_lt_mul_right _ hScale.le
  have hP : 0 ≤ n^2*r^4 := by positivity
  nlinarith only [hpower,hCompareSq,hP]

theorem euclidean_gap {n D S q r : ℤ} (hn : 2 ≤ n) (hD : 0 < D) (hq : 2 ≤ q)
    (hr : 0 ≤ r) (hRlt : r < D) (hdiv : D*S=n^7+1) (hR : q*D+r=n^3)
    (hSize : 20*q^12 ≤ n) : 2*n^5 < 5*r^4 := by
  have hn0 : 0 < n := by omega
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  obtain ⟨h,e,hh,he,hD',hquad,hc,hnorm⟩ := euclidean_norm hn0 hD hq0 hr hdiv hR
  have hBig := euclidean_cofactor_large hn0 hq1 hh he hquad hc hnorm hSize
  have hqPow := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) hq1 12
  have hn20 : 20 ≤ n := by nlinarith only [hqPow,hSize]
  exact large_cofactor_gap hn20 hD hq hr hRlt hR hD' hBig

/-- The rational complement has a power gap even without a small fixed quotient. -/
theorem euclidean_gap_or {n D S q r : ℤ} (hD : 0 < D) (hq : 2 ≤ q)
    (hr : 0 ≤ r) (hRlt : r < D) (hdiv : D*S=n^7+1) (hR : q*D+r=n^3)
    (hnq : 20*q ≤ n) : 2*n^5 < 5*r^4 ∨ n^8 < 18*q^6*r^6 := by
  have hn20 : 20 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨h,e,hh,he,hD',hquad,hc,hnorm⟩ := euclidean_norm hn0 hD hq0 hr hdiv hR
  by_cases hBig : q^2*n < h^2
  · exact Or.inl (large_cofactor_gap hn20 hD hq hr hRlt hR hD' hBig)
  · right
    have hHeight := small_cofactor_height hn0 (show 1 ≤ q by omega) hh he hquad hc hnorm
      hnq (le_of_not_gt hBig)
    have hr1 : 1 ≤ r := by
      by_contra! hr0
      have hrzero : r=0 := by omega
      rw [hrzero] at hD' hR
      norm_num at hD' hR
      have hp := mul_le_mul_of_nonneg_right (show 1 ≤ h by omega) hD.le
      have hDone : D=1 := by linarith only [hp,hD',hD]
      rw [hDone,mul_one] at hR
      have hnpow := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) (show 1 ≤ n by omega) 2
      have hN3 := mul_le_mul_of_nonneg_left hnpow hn0.le
      nlinarith only [hN3,hR,hnq,hq]
    have hNC := n_cube_lt_complement hD hq hRlt hR
    have hMul := mul_lt_mul_of_pos_left hNC hh
    have hScale := mul_le_mul_of_nonneg_left (scaled_square hn20 hr1)
      (show 0 ≤ 3*q by omega)
    have hR2 : 40*h*n^2 < 63*q*r^2 := by
      apply lt_of_mul_lt_mul_right _ hn0.le
      have hScaleD := congrArg (fun z : ℤ => 60*q*z) hD'
      nlinarith only [hMul,hScale,hScaleD]
    have hCub := pow_lt_pow_left₀ hR2 (show 0 ≤ 40*h*n^2 by positivity) (by decide : 3 ≠ 0)
    have hCubQ := mul_lt_mul_of_pos_left hCub (show 0 < 40*q^3 by positivity)
    have hHeightN := mul_lt_mul_of_pos_right hHeight (show 0 < 64000*n^6 by positivity)
    have hNN : 0 ≤ q^6*r^6 := by positivity
    nlinarith only [hCubQ,hHeightN,hNN]

/-- Read the Euclidean quotient and remainder from the natural-number carries. -/
private theorem nat_chart {n A L D m : ℕ}
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hfar : 2*D ≤ n^3) :
    let q : ℤ := (n^3/D : ℕ)
    let r : ℤ := (n^3%D : ℕ)
    0 < (D:ℤ) ∧ 2 ≤ q ∧ 0 ≤ r ∧ r < (D:ℤ) ∧
      (D:ℤ)*((A:ℤ)*(n:ℤ)^2+L)=(n:ℤ)^7+1 ∧ q*D+r=(n:ℤ)^3 := by
  have hD : 0 < D := by
    by_contra! h0
    have h : D=0 := by omega
    simp [h] at hright
  have hD2 : 2 ≤ n^3/D := (Nat.le_div_iff_mul_le hD).2 hfar
  have hR : (n^3/D)*D+n^3%D=n^3 := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div (n^3) D
  have hRlt : n^3%D < D := Nat.mod_lt _ hD
  have hl : (A:ℤ)*D+m=(n:ℤ)^5 := by exact_mod_cast hleft
  have hr : (L:ℤ)*D=(m:ℤ)*(n:ℤ)^2+1 := by exact_mod_cast hright
  have hdiv : (D:ℤ)*((A:ℤ)*(n:ℤ)^2+L)=(n:ℤ)^7+1 := by
    linear_combination (n:ℤ)^2*hl+hr
  exact ⟨by exact_mod_cast hD,by exact_mod_cast hD2,by positivity,
    by exact_mod_cast hRlt,hdiv,by exact_mod_cast hR⟩

/-- A smaller base threshold already rules out residues of size at most the base. -/
theorem euclidean_linear_gap {n D S q r : ℤ} (hD : 0 < D) (hq : 2 ≤ q)
    (hr : 0 ≤ r) (hRlt : r < D) (hdiv : D*S=n^7+1) (hR : q*D+r=n^3)
    (hnq : 20*q ≤ n) (hHeight : 40*q^6 ≤ 9*n^2) : n < r := by
  by_contra! hrn
  have hn0 : 0 < n := by omega
  have hq0 : 0 < q := by omega
  obtain ⟨h,e,hh,he,hD',hquad,hc,hnorm⟩ := euclidean_norm hn0 hD hq0 hr hdiv hR
  have hDlarge : n+1 < D := by
    by_contra! hsmall
    have hND := mul_le_mul_of_nonneg_left hsmall (show 0 ≤ q+1 by omega)
    have hQN := mul_le_mul_of_nonneg_right (show q+1 ≤ n by omega) (show 0 ≤ n+1 by omega)
    have hNP := mul_nonneg hn0.le (show 0 ≤ n-2 by omega)
    have hNP' : n+1 ≤ n^2 := by nlinarith only [hNP,hnq,hq]
    have hNC := mul_le_mul_of_nonneg_left hNP' hn0.le
    nlinarith only [hR,hRlt,hND,hQN,hNC]
  have hrpow := pow_le_pow_left₀ hr hrn 2
  have hrpowN := mul_le_mul_of_nonneg_left hrpow hn0.le
  have hhq : h ≤ q := by
    by_contra! hlarge
    have hp := mul_le_mul_of_nonneg_right (show q+1 ≤ h by omega) hD.le
    nlinarith only [hD',hR,hDlarge,hrpowN,hrn,hp]
  have hhpow := pow_le_pow_left₀ hh.le hhq 2
  have hQn := mul_le_mul_of_nonneg_left (show 1 ≤ n by omega) (sq_nonneg q)
  have hsmall : h^2 ≤ q^2*n := by nlinarith only [hhpow,hQn]
  have hNlow := small_cofactor_height hn0 (show 1 ≤ q by omega) hh he hquad hc hnorm hnq hsmall
  have hhp3 := pow_le_pow_left₀ hh.le hhq 3
  have hbound := mul_le_mul_of_nonneg_left hhp3 (show 0 ≤ 40*q^3 by positivity)
  nlinarith only [hNlow,hbound,hHeight]

/-- The far-complement gap in the original natural-number carries. -/
theorem nat_far_complement_gap {n A L D m : ℕ} (hn : 2 ≤ n)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hfar : 2*D ≤ n^3)
    (hSize : 20*(n^3/D)^12 ≤ n) : 2*n^5 < 5*(n^3%D)^4 := by
  obtain ⟨hD,hq,hr,hrD,hdiv,hR⟩ := nat_chart hleft hright hfar
  exact_mod_cast euclidean_gap (by exact_mod_cast hn) hD hq hr hrD hdiv hR
    (by exact_mod_cast hSize)

theorem nat_far_complement_gap_or {n A L D m : ℕ}
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hfar : 2*D ≤ n^3)
    (hSize : 20*(n^3/D) ≤ n) :
    2*n^5 < 5*(n^3%D)^4 ∨ n^8 < 18*(n^3/D)^6*(n^3%D)^6 := by
  obtain ⟨hD,hq,hr,hrD,hdiv,hR⟩ := nat_chart hleft hright hfar
  exact_mod_cast euclidean_gap_or hD hq hr hrD hdiv hR (by exact_mod_cast hSize)

/-- Away from the small-base range, the far carry exceeds the quadratic multiple
set by the Euclidean quotient. -/
theorem nat_far_complement_linear_gap {n A L D m : ℕ}
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hfar : 2*D ≤ n^3)
    (hm : m < n^3) (hSize : 20*(n^3/D) ≤ n) (hHeight : 40*(n^3/D)^6 ≤ 9*n^2) :
    n < n^3%D ∧ (n^3/D)*n^2 < A := by
  obtain ⟨hD,hq,hr,hrD,hdiv,hR⟩ := nat_chart hleft hright hfar
  have hGap := euclidean_linear_gap hD hq hr hrD hdiv hR
    (by exact_mod_cast hSize) (by exact_mod_cast hHeight)
  refine ⟨by exact_mod_cast hGap,?_⟩
  let q : ℤ := (n^3/D : ℕ)
  let r : ℤ := (n^3%D : ℕ)
  change q*D+r=(n:ℤ)^3 at hR
  change (n:ℤ)<r at hGap
  have hl : (A:ℤ)*D+m=(n:ℤ)^5 := by exact_mod_cast hleft
  have hmZ : (m:ℤ)<(n:ℤ)^3 := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hGap.le (sq_nonneg (n:ℤ))
  have hlt : q*(n:ℤ)^2*D < (A:ℤ)*D := by
    have hEq : ((A:ℤ)-q*(n:ℤ)^2)*D=(n:ℤ)^2*r-m := by
      linear_combination hl-(n:ℤ)^2*hR
    nlinarith only [hmul,hmZ,hEq]
  have hcmp := lt_of_mul_lt_mul_right hlt hD.le
  dsimp only [q] at hcmp
  exact_mod_cast hcmp

/-- The signed second carry gives the cubic whose square determines the base. -/
theorem elliptic_pivot {n q r h e : ℤ}
    (hquad : q*r^2=h*n^2-e) (hc : n*e=h*r+q)
    (hnorm : n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3) :
    let w := q*e^2-h^3
    let z := q*e*r-h^2*n
    h*z=w*n-q^2*e ∧ z^2=q^3*h-w*e := by
  dsimp only
  constructor
  · linear_combination -q*e*hc
  · linear_combination q*e^2*hquad+2*q*h*n*e*hc+h*hnorm

/-- The zero discriminant-index case forces the excluded base one. -/
theorem elliptic_index_nonzero {n q h e : ℤ} (hn : 2 ≤ n) (hh : 0 < h) (he : 0 < e)
    (hnorm : n^2*(h^3-q*e^2)=(h^2-2*q^2*n)*e+q^3) :
    q*e^2-h^3 ≠ 0 := by
  intro hz
  have hqCube : q*e^2=h^3 := by linarith only [hz]
  let g : ℤ := Int.gcd e h
  have hg : 0 < g := by
    change (0:ℤ) < (Int.gcd e h : ℤ)
    exact_mod_cast Int.gcd_pos_of_ne_zero_left h he.ne'
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left e h
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right e h
  change e=g*a at ha
  change h=g*b at hb
  have ha0 : 0 < a := by
    by_contra! hnpos
    have hprod := mul_nonpos_of_nonneg_of_nonpos hg.le hnpos
    linarith only [ha,he,hprod]
  have hb0 : 0 < b := by
    by_contra! hnpos
    have hprod := mul_nonpos_of_nonneg_of_nonpos hg.le hnpos
    linarith only [hb,hh,hprod]
  have hab : IsCoprime a b := by
    let x := Int.gcdA e h
    let y := Int.gcdB e h
    refine ⟨x,y,?_⟩
    have hbez : g=e*x+h*y := Int.gcd_eq_gcd_ab e h
    apply mul_left_cancel₀ hg.ne'
    rw [ha,hb] at hbez
    linear_combination -hbez
  have hReduced : q*a^2=g*b^3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hg.ne')
    rw [ha,hb] at hqCube
    linear_combination hqCube
  have haDiv : a^2 ∣ g := by
    have haProd : a^2 ∣ g*b^3 := ⟨q,by linear_combination -hReduced⟩
    exact ((hab.pow_left (m := 2)).pow_right (n := 3)).dvd_of_dvd_mul_right haProd
  obtain ⟨j,hj⟩ := haDiv
  have hj0 : 0 < j := by
    by_contra! hnpos
    have hprod := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hnpos
    linarith only [hj,hg,hprod]
  have hqJ : q=j*b^3 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha0.ne')
    rw [hj] at hReduced
    linear_combination hReduced
  have heJ : e=j*a^3 := by
    rw [hj] at ha
    linear_combination ha
  have hhJ : h=j*a^2*b := by
    rw [hj] at hb
    linear_combination hb
  have hNorm0 : (2*q^2*n-h^2)*e=q^3 := by
    linear_combination hnorm+n^2*hz
  rw [hqJ,heJ,hhJ] at hNorm0
  have hUnit : 2*a^3*b^4*n=a^7+b^7 := by
    have hjb : 0 < j^3*b^2 := by positivity
    apply mul_left_cancel₀ hjb.ne'
    linear_combination hNorm0
  have hAb : a ∣ b^7 := ⟨2*a^2*b^4*n-a^6,by linear_combination -hUnit⟩
  have hBa : b ∣ a^7 := ⟨2*a^3*b^3*n-b^6,by linear_combination -hUnit⟩
  have hA1 : a=1 := by
    have hCases := Int.isUnit_iff.mp ((hab.pow_right (n := 7)).isUnit_of_dvd hAb)
    omega
  have hB1 : b=1 := by
    have hCases := Int.isUnit_iff.mp ((hab.symm.pow_right (n := 7)).isUnit_of_dvd hBa)
    omega
  rw [hA1,hB1] at hUnit
  norm_num at hUnit
  omega

theorem euclidean_elliptic {n D S q r : ℤ} (hn : 2 ≤ n) (hD : 0 < D) (hq : 0 < q)
    (hr : 0 ≤ r) (hdiv : D*S=n^7+1) (hR : q*D+r=n^3) :
    ∃ h e w z : ℤ, 0 < h ∧ 0 < e ∧ h*D=n*r^2+1 ∧ w=q*e^2-h^3 ∧ w ≠ 0 ∧
      h*z=w*n-q^2*e ∧ z^2=q^3*h-w*e := by
  obtain ⟨h,e,hh,he,hD',hquad,hc,hnorm⟩ :=
    euclidean_norm (show 0 < n by omega) hD hq hr hdiv hR
  obtain ⟨hZ,hZ2⟩ := elliptic_pivot hquad hc hnorm
  exact ⟨h,e,q*e^2-h^3,q*e*r-h^2*n,hh,he,hD',rfl,
    elliptic_index_nonzero hn hh he hnorm,hZ,hZ2⟩

theorem nat_far_complement_elliptic {n A L D m : ℕ} (hn : 2 ≤ n)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1) (hfar : 2*D ≤ n^3) :
    let q : ℤ := (n^3/D : ℕ)
    let r : ℤ := (n^3%D : ℕ)
    ∃ h e w z : ℤ, 0 < h ∧ 0 < e ∧ h*D=(n:ℤ)*r^2+1 ∧ w=q*e^2-h^3 ∧ w ≠ 0 ∧
      h*z=w*n-q^2*e ∧ z^2=q^3*h-w*e := by
  obtain ⟨hD,hq,hr,_,hdiv,hR⟩ := nat_chart hleft hright hfar
  exact euclidean_elliptic (by exact_mod_cast hn) hD (show 0 < _ by omega) hr hdiv hR

end A066023FarComplement

namespace OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1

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

private def Elliptic (n D : ℕ) : Prop :=
  let q : ℤ := (n^3/D : ℕ)
  let r : ℤ := (n^3%D : ℕ)
  ∃ h e w z : ℤ, 0 < h ∧ 0 < e ∧ h*D=(n:ℤ)*r^2+1 ∧ w=q*e^2-h^3 ∧ w ≠ 0 ∧
    h*z=w*n-q^2*e ∧ z^2=q^3*h-w*e

/-- For large Euclidean quotient, the cubic equation and nonzero recovery
coefficient are available without a size restriction. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ), Chart n A L D m → 2*D ≤ n^3 → 2*((n:ℤ)^2-1) < (A:ℤ) →
    n < 20*(n^3/D) → Elliptic n D → False

/-- The middle quotient range also has a power gap for the Euclidean residue. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ), Chart n A L D m → 2*D ≤ n^3 → 2*((n:ℤ)^2-1) < (A:ℤ) →
    20*(n^3/D) ≤ n → 9*n^2 < 40*(n^3/D)^6 → Elliptic n D →
    (2*n^5 < 5*(n^3%D)^4 ∨ n^8 < 18*(n^3/D)^6*(n^3%D)^6) → False

/-- At smaller quotient the remainder exceeds the base and the first carry
exceeds the corresponding quadratic multiple. -/
def H3 : Prop :=
  ∀ (n A L D m : ℕ), Chart n A L D m → 2*D ≤ n^3 → 2*((n:ℤ)^2-1) < (A:ℤ) →
    20*(n^3/D) ≤ n → 40*(n^3/D)^6 ≤ 9*n^2 → Elliptic n D →
    n < n^3%D → (n^3/D)*n^2 < A →
    (20*(n^3/D)^12 ≤ n → 2*n^5 < 5*(n^3%D)^4) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a066023_R4_H2_R1_H3_R1.H2 := by
  intro high middle low n A L D m chart hFar hFirst
  rcases chart with ⟨hn,hA,hL,hprim,hnd,hleft,hright,hD,hDU,hhom,hm,ht,hOriginal⟩
  have hChart : Chart n A L D m :=
    ⟨hn,hA,hL,hprim,hnd,hleft,hright,hD,hDU,hhom,hm,ht,hOriginal⟩
  have hElliptic : Elliptic n D :=
    A066023FarComplement.nat_far_complement_elliptic hn hleft hright hFar
  by_cases hN : 20*(n^3/D) ≤ n
  · by_cases hHeight : 40*(n^3/D)^6 ≤ 9*n^2
    · obtain ⟨hGap,hA⟩ := A066023FarComplement.nat_far_complement_linear_gap
        hleft hright hFar ht hN hHeight
      exact low n A L D m hChart hFar hFirst hN hHeight hElliptic hGap hA
        (A066023FarComplement.nat_far_complement_gap hn hleft hright hFar)
    · exact middle n A L D m hChart hFar hFirst hN (lt_of_not_ge hHeight) hElliptic
        (A066023FarComplement.nat_far_complement_gap_or hleft hright hFar hN)
  · exact high n A L D m hChart hFar hFirst (lt_of_not_ge hN) hElliptic

end OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1
