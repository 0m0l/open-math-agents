import OMAReductions.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1

namespace LittleMimir.A066023.DominantDeficit

private def phi (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1
private def bSlope (b : ℤ) : ℤ := 2*b-1
private def bLinear (b : ℤ) : ℤ := b^2-b-1
private def bConstant (b : ℤ) : ℤ := b^3-b^2+b
private def baseTail (b : ℤ) : ℤ := 1+(b-1)*b^3

private theorem deficit_division (b n l : ℤ) :
    let r := n-b-l
    let q := n^3+(b-1)*(n^2+b*n+b^2)+r
    let P := (bSlope b*r+baseTail b)*n^2+(bLinear b*r-1)*n+
      r^2+bConstant b*r+baseTail b
    phi n = ((n-b)*n^2+l)*q+P := by
  unfold phi bSlope bLinear bConstant baseTail
  dsimp
  ring

private theorem base_coefficients {b : ℤ} (hb : 4≤b) :
    let a := bSlope b
    let e := bLinear b
    let f := bConstant b
    let C := baseTail b
    0<a ∧ a<2*b ∧ 2*b≤e ∧ e+2≤b^2 ∧ 0<f ∧ f<b^3 ∧
      3*b^3≤C ∧ C+e+1<b^4 ∧ C<b^4 := by
  let z := b-4
  have hz : 0≤z := by dsimp [z]; omega
  have hzet : b=z+4 := by dsimp [z]; ring
  intro a e f C
  dsimp [a,e,f,C,bSlope,bLinear,bConstant,baseTail]
  rw [hzet]
  have h0 := pow_nonneg hz 2
  have h1 := pow_nonneg hz 3
  have h2 := pow_nonneg hz 4
  exact ⟨by omega,by omega,by nlinarith only [hz,h0],
    by omega,by nlinarith only [hz,h0,h1],
    by nlinarith only [hz,h0],by nlinarith only [hz,h0,h1,h2],
    by nlinarith only [hz,h0,h1],by nlinarith only [hz,h0,h1]⟩

private theorem tail_indices {b n l : ℤ} (hb : 4≤b) (hn : 2*b^4≤n)
    (hL : 0<l) (hr : 4≤n-b-l) (hdvd : (n-b)*n^2+l∣phi n) :
    let a := bSlope b
    let e := bLinear b
    let f := bConstant b
    let C := baseTail b
    let r := n-b-l
    ∃ j s : ℤ, 1 ≤ j ∧ j ≤ a ∧ 1 ≤ s ∧ s ≤ e+1 ∧
      a*r=j*(n-b)-C-s ∧
      (e*r-1)*n+r^2+f*r+C-j*l=s*n^2 := by
  let a := bSlope b
  let e := bLinear b
  let f := bConstant b
  let C := baseTail b
  let r := n-b-l
  let S := (n-b)*n^2+l
  let q := n^3+(b-1)*(n^2+b*n+b^2)+r
  let P := (a*r+C)*n^2+(e*r-1)*n+r^2+f*r+C
  have hb0 : 0<b := by omega
  have hr0 : 0<r := by omega
  have hrn : r<n := by dsimp [r]; omega
  have hn0 : 0<n := by omega
  have hnb : 0<n-b := by omega
  have hLn : l<n := by omega
  have hS : 0<S := by dsimp [S]; positivity
  obtain ⟨ha,ha2,he,he2,hf,hf3,hC3,hCe,hC4⟩ := base_coefficients hb
  have he0 : 0<e := by omega
  have hC : 0<C := lt_of_lt_of_le (by positivity : 0<3*b^3) hC3
  have hN2 : b^3+1<n := by
    have hP4 := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) hb 3
    have hmul := mul_le_mul_of_nonneg_right (show (1:ℤ)≤b by omega)
      (show 0≤b^3 by positivity)
    norm_num at hP4
    nlinarith only [hn,hP4,hmul]
  have hSmall : f*r+C<n^2 := by
    have hfr : f*r < b^3*n :=
      (mul_lt_mul_of_pos_left hrn hf).trans (mul_lt_mul_of_pos_right hf3 hn0)
    have hCn : C<n := by
      nlinarith only [hC4,hn,pow_nonneg hb0.le 4]
    have hmul := mul_lt_mul_of_pos_right hN2 hn0
    nlinarith only [hfr,hCn,hmul]
  have her : 0<e*r-1 := by
    have h := mul_le_mul he (show 4≤r from hr) (by decide : (0:ℤ)≤4)
      he0.le
    nlinarith only [h,hb]
  have hP0 : 0<P := by dsimp only [P]; positivity
  have hPBig : P<(a+1)*S := by
    have hAr := mul_lt_mul_of_pos_left hrn ha
    have her' := mul_lt_mul_of_pos_left hrn he0
    have hA := mul_le_mul_of_nonneg_right hAr.le (sq_nonneg n)
    have hE := mul_le_mul_of_nonneg_right her'.le hn0.le
    have hr2 := pow_le_pow_left₀ hr0.le hrn.le 2
    have hUpper : P < a*n^3+(b^4+1)*n^2 := by
      have hCN := mul_lt_mul_of_pos_right hCe (sq_pos_of_pos hn0)
      dsimp only [P]
      nlinarith only [hA,hE,hr2,hSmall,hCN,hn0]
    have hbSqBound : 2*b^2+1<b^4 := by
      have hB4 := pow_le_pow_left₀ (by decide : (0:ℤ)≤4) hb 2
      norm_num at hB4
      have hMul := mul_nonneg (show 0≤b^2-3 by omega) (sq_nonneg b)
      nlinarith only [hMul,hB4]
    have hNBound : b^4+1+2*b^2<n := by omega
    have hMul := mul_lt_mul_of_pos_right hNBound (sq_pos_of_pos hn0)
    have hSlide : a*n^3+(b^4+1)*n^2<(a+1)*S := by
      dsimp [a,S,bSlope]
      nlinarith only [hMul,mul_pos (show 0<2*b by positivity) hL]
    exact hUpper.trans hSlide
  have hDivide : S∣P := by
    have h := dvd_sub hdvd (dvd_mul_right S q)
    change S∣phi n-S*q at h
    have hsplit : phi n=S*q+P := deficit_division b n l
    rwa [hsplit,add_sub_cancel_left] at h
  obtain ⟨j,hj⟩ := hDivide
  have hj0 : 0<j := (mul_pos_iff_of_pos_left hS).mp (hj ▸ hP0)
  have hjA : j≤a := by
    have h := (lt_of_mul_lt_mul_left (by rwa [← hj,mul_comm S (a+1)]) hS.le :
      j<a+1)
    omega
  let U := (e*r-1)*n+r^2+f*r+C-j*l
  have hU0 : 0<U := by
    have herj : j≤e*r-1 := by
      have h := mul_le_mul he (show 4≤r from hr) (by decide : (0:ℤ)≤4)
        he0.le
      dsimp [a,bSlope] at hjA
      nlinarith only [h,hjA,hb]
    have h1 := mul_le_mul_of_nonneg_right herj hn0.le
    have h2 := mul_lt_mul_of_pos_left hLn hj0
    dsimp only [U]
    nlinarith only [h1,h2,sq_nonneg r,mul_pos hf hr0,hC]
  have hUcap : U < (e+2)*n^2 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrn.le he0.le) hn0.le
    have h2 := pow_le_pow_left₀ hr0.le hrn.le 2
    dsimp only [U]
    nlinarith only [h1,h2,hSmall,mul_pos hj0 hL,hn0]
  let s := j*(n-b)-a*r-C
  have hs : U=s*n^2 := by
    dsimp [P,S] at hj
    dsimp [U,s]
    linear_combination hj
  have hs0 : 0<s := (mul_pos_iff_of_pos_right (sq_pos_of_pos hn0)).mp (hs ▸ hU0)
  have hsHi : s≤e+1 := by
    have h : s<e+2 := lt_of_mul_lt_mul_right (hs ▸ hUcap) (sq_nonneg n)
    omega
  exact ⟨j,s,by omega,hjA,by omega,hsHi,by dsimp [s]; ring,hs⟩

/-- Leading coefficient of the fixed-deficit quotient equation. -/
private def p2 (b j s : ℤ) :=
  j^2+bSlope b*bLinear b*j-(bSlope b)^2*s
/-- Linear coefficient of the fixed-deficit quotient equation. -/
private def p1 (b j s : ℤ) :=
  let a := bSlope b
  let B := j*b+baseTail b+s
  (-a)*bLinear b*B-a^2-2*j*B+a*bConstant b*j-j*a*(a-j)
/-- Constant coefficient of the fixed-deficit quotient equation. -/
private def p0 (b j s : ℤ) :=
  let a := bSlope b
  let B := j*b+baseTail b+s
  B^2-a*bConstant b*B+a^2*baseTail b+j*a*(a*b-B)

private theorem quadratic_eq_tail {b n l j s : ℤ}
    (hR : bSlope b*(n-b-l)=j*(n-b)-baseTail b-s) :
    p2 b j s*n^2+p1 b j s*n+p0 b j s =
      (bSlope b)^2*((bLinear b*(n-b-l)-1)*n+(n-b-l)^2+
        bConstant b*(n-b-l)+baseTail b-j*l-s*n^2) := by
  let a := bSlope b
  let e := bLinear b
  let w := j*(n-b)-baseTail b-s
  let r := n-b-l
  have hw : a*r=w := hR
  calc
    p2 b j s*n^2+p1 b j s*n+p0 b j s =
        (a*e*w-a^2)*n+w^2+a*bConstant b*w+a^2*baseTail b-
          j*a*(a*(n-b)-w)-a^2*s*n^2 := by
      dsimp [a,e,w,p2,p1,p0]
      ring
    _ = _ := by
      rw [← hw]
      dsimp [a,e,r]
      ring

private theorem leading_separation {b j s : ℤ}
    (hb : 4≤b) (hj : 1≤j) (hjhi : j≤bSlope b) (hpos : 0<p2 b j s) :
    3*bSlope b≤16*p2 b j s := by
  let a := bSlope b
  let M := a*j-4*s
  let G := j*(5*a-4*j)
  have ha : 7≤a := by dsimp [a,bSlope]; omega
  have hG : 0<G := by
    dsimp [G]
    exact mul_pos (by omega) (by omega)
  have hEq : 4*p2 b j s=a^2*M-G := by
    dsimp [p2,a,M,G,bSlope,bLinear]
    ring
  by_cases hs : 4*j<a
  · have hM : 1≤M := by
      by_contra! hBad
      have hnm := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) (show M≤0 by omega)
      linarith only [hEq,hG,hpos,hnm]
    have hM1 := mul_le_mul_of_nonneg_left hM (sq_nonneg a)
    have hGap : a^2-G=(a-j)*(a-4*j) := by dsimp [G]; ring
    have hLarge := mul_le_mul_of_nonneg_left (show 1≤a-4*j by omega)
      (show 0≤a-j by omega)
    change 3*a≤16*p2 b j s
    nlinarith only [hM1,hEq,hGap,hLarge,hs]
  · have hG1 : a^2≤G := by
      have hp := mul_nonneg (show 0≤a-j by omega) (show 0≤4*j-a by omega)
      dsimp [G]
      nlinarith only [hp]
    have hM : 2≤M := by
      by_contra! hBad
      have hM1 := mul_le_mul_of_nonneg_left (show M≤1 by omega) (sq_nonneg a)
      linarith only [hM1,hEq,hG1,hpos]
    have hM2 := mul_le_mul_of_nonneg_left hM (sq_nonneg a)
    have hG2 : 16*G≤25*a^2 := by
      dsimp [G]
      nlinarith only [sq_nonneg (8*j-5*a)]
    have hMass := mul_nonneg (show 0≤a by omega) (show 0≤7*a-12 by omega)
    change 3*a≤16*p2 b j s
    nlinarith only [hM2,hEq,hG2,hMass]

private theorem tail_coefficient_control {b j s : ℤ} (hb : 4 ≤ b)
    (hj : 1 ≤ j) (hjHi : j ≤ bSlope b) (hs : 1 ≤ s) (hsHi : s ≤ bLinear b + 1) :
    p1 b j s < 0 ∧ p0 b j s < 0 ∧ -p1 b j s < 3*b^7 ∧ -p0 b j s < 3*b^8 := by
  let a := bSlope b
  let e := bLinear b
  let f := bConstant b
  let C := baseTail b
  let B := j*b+C+s
  obtain ⟨ha,ha2,he,he2,hf,hf3,hC3,_,_⟩ := base_coefficients hb
  have hb0 : 0 < b := by omega
  have hj0 : 0 < j := by omega
  have he0 : 0 < e := by omega
  have hjlt : j < 2*b := lt_of_le_of_lt hjHi ha2
  have hb3 : 0 < b^3 := by positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity : 0 < 3*b^3) hC3
  have hJB : 0 ≤ j*b := by positivity
  have hJAC : 0 ≤ j*a*(a-j) := by
    exact mul_nonneg (mul_nonneg hj0.le ha.le) (sub_nonneg.mpr hjHi)
  have hCB : C ≤ B := by dsimp only [B]; omega
  have hB0 : 0 < B := hC.trans_le hCB
  have hB3 : 3*b^3 ≤ B := hC3.trans hCB
  have hAB : a*b < B := by
    have hb23 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (sq_nonneg b)
    have hab := mul_lt_mul_of_pos_right ha2 hb0
    nlinarith only [hab,hB3,hb23,sq_nonneg b,hb3]
  have hB4 : B < b^4 := by
    have hBound := mul_le_mul_of_nonneg_right hjHi hb0.le
    have hCap : a*b+C+(e+1) < b^4 := by
      let z := b-4
      have hz : 0 ≤ z := by dsimp [z]; omega
      have hzet : b=z+4 := by dsimp [z]; ring
      dsimp [a,C,e,bSlope,baseTail,bLinear]
      rw [hzet]
      nlinarith only [hz,sq_nonneg z,pow_nonneg hz 3]
    dsimp only [B]
    linarith only [hBound,hsHi,hCap]
  have hAfin : a*f = b^4+b*(b-1)^3 := by dsimp [a,f,bSlope,bConstant]; ring
  have hP1 : p1 b j s < 0 := by
    have hFJ : f*j < b^3*(2*b) :=
      (mul_lt_mul_of_pos_right hf3 hj0).trans (mul_lt_mul_of_pos_left hjlt hb3)
    have hEB : (2*b)*b^3 ≤ e*B :=
      mul_le_mul he (by linarith only [hB3,hb3]) hb3.le he0.le
    have hAF := mul_lt_mul_of_pos_left (show f*j < e*B by
      nlinarith only [hFJ,hEB]) ha
    change (-a)*e*B-a^2-2*j*B+a*f*j-j*a*(a-j) < 0
    nlinarith only [hAF,hJAC,sq_nonneg a,mul_pos hj0 hB0]
  have hP0 : p0 b j s < 0 := by
    have hb1 : 0 < b-1 := by omega
    have hASq := pow_le_pow_left₀ ha.le (show a ≤ 3*(b-1) by
      dsimp [a,bSlope]; omega) 2
    have hBProd : 9 < b*(b-1) := by
      have h := mul_le_mul (show (4:ℤ) ≤ b from hb) (show 3 ≤ b-1 by omega)
        (by decide : (0:ℤ) ≤ 3) hb0.le
      nlinarith only [h]
    have hLarge := mul_lt_mul_of_pos_right hBProd (sq_pos_of_pos hb1)
    have hGrow : a^2 < a*f-B := by nlinarith only [hASq,hLarge,hAfin,hB4]
    have hGrowB := mul_lt_mul_of_pos_right hGrow hB0
    have hCB2 := mul_le_mul_of_nonneg_left hCB (sq_nonneg a)
    have hEnd := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hj0.le ha.le)
      (sub_nonpos.mpr hAB.le)
    change B^2-a*f*B+a^2*C+j*a*(a*b-B) < 0
    nlinarith only [hGrowB,hCB2,hEnd]
  have hP1Bound : -p1 b j s < 3*b^7 := by
    have hLead : a*e+2*j ≤ a*b^2 := by
      have h := mul_le_mul_of_nonneg_left he2 ha.le
      nlinarith only [h,hjHi]
    have hBig : (a*e+2*j)*B < 2*b^7 := by
      have h1 := mul_le_mul_of_nonneg_right hLead hB0.le
      have hA := mul_lt_mul_of_pos_right ha2 (sq_pos_of_pos hb0)
      have h2 := mul_lt_mul_of_pos_right hA hB0
      have h3 := mul_lt_mul_of_pos_left hB4 (show 0 < 2*b^3 by positivity)
      nlinarith only [h1,h2,h3]
    have hUpperOrd := mul_le_mul_of_nonneg_right hjHi ha.le
    have hSmall : a^2+j*a*(a-j) ≤ b^7 := by
      have hA2 := pow_le_pow_left₀ ha.le ha2.le 2
      have hA3 := pow_le_pow_left₀ ha.le ha2.le 3
      have hReduction := mul_le_mul hUpperOrd (show a-j ≤ a by omega)
        (sub_nonneg.mpr hjHi) (mul_nonneg ha.le ha.le)
      have hB2 := mul_le_mul_of_nonneg_right hb (sq_nonneg b)
      have hB4Num := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hb 4
      norm_num at hB4Num
      have hB7 := mul_le_mul_of_nonneg_right (show 9 ≤ b^4 by omega) hb3.le
      nlinarith only [hA2,hA3,hReduction,hB2,hB7]
    change -((-a)*e*B-a^2-2*j*B+a*f*j-j*a*(a-j)) < 3*b^7
    nlinarith only [hBig,hSmall,mul_pos (mul_pos ha hf) hj0]
  have hP0Bound : -p0 b j s < 3*b^8 := by
    have hAF : a*f < 2*b^4 := by
      have h₁ := mul_lt_mul_of_pos_right ha2 hf
      have h₂ := mul_lt_mul_of_pos_left hf3 (show 0 < 2*b by positivity)
      nlinarith only [h₁,h₂]
    have hJA : j*a ≤ b^4 := by
      have h₁ := mul_le_mul_of_nonneg_right hjHi ha.le
      have h₂ := pow_le_pow_left₀ ha.le ha2.le 2
      have hB2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hb 2
      norm_num at hB2
      have h₃ := mul_le_mul_of_nonneg_right (show 4 ≤ b^2 by omega) (sq_nonneg b)
      nlinarith only [h₁,h₂,h₃]
    have hABnd := mul_lt_mul_of_pos_right (show a*f+j*a < 3*b^4 by linarith) hB0
    have hBBnd := mul_lt_mul_of_pos_left hB4 (show 0 < 3*b^4 by positivity)
    have hPlus := mul_nonneg (mul_nonneg hj0.le ha.le) (mul_nonneg ha.le hb0.le)
    change -(B^2-a*f*B+a^2*C+j*a*(a*b-B)) < 3*b^8
    nlinarith only [hABnd,hBBnd,hPlus,mul_nonneg (sq_nonneg a) hC.le,sq_nonneg B]
  exact ⟨hP1,hP0,hP1Bound,hP0Bound⟩

private theorem tail_root_scale {b n j s : ℤ} (hb : 4 ≤ b) (hn : 2*b^4 ≤ n)
    (hP1Bound : -p1 b j s < 3*b^7) (hP0Bound : -p0 b j s < 3*b^8)
    (hQ : p2 b j s*n^2+p1 b j s*n+p0 b j s = 0) : p2 b j s*n < 4*b^7 := by
  have hb0 : 0 < b := by omega
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hn3 : 3*b < n := by
    have hB3 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hb 3
    norm_num at hB3
    have hMul := mul_lt_mul_of_pos_right (show 3 < b^3 by omega) hb0
    nlinarith only [hMul,hn,pow_nonneg hb0.le 4]
  have hP1N := mul_lt_mul_of_pos_right hP1Bound hn0
  have hP0N := mul_lt_mul_of_pos_right hn3 (show 0 < b^7 by positivity)
  apply lt_of_mul_lt_mul_right _ hn0.le
  nlinarith only [hP1N,hP0N,hQ,hP0Bound]

/-- Above the small-base prefix, each fixed deficit has only a quadratic root to check for
    each pair of bounded quotient indices. The quadratic's leading coefficient further narrows
    the second index to an interval of length less than `2*b^3/(2*b-1)^2`. -/
theorem exists_tail_quadratic {b n l : ℤ} (hb : 4 ≤ b) (hn : 2*b^4 ≤ n)
    (hL : 0 < l) (hr : 4 ≤ n-b-l)
    (hdvd : (n-b)*n^2+l ∣ n^6-n^5+n^4-n^3+n^2-n+1) :
    ∃ j s : ℤ, 1 ≤ j ∧ j ≤ 2*b-1 ∧ 1 ≤ s ∧ s ≤ b^2-b ∧
      (2*b-1)*(n-b-l) = j*(n-b)-(1+(b-1)*b^3)-s ∧
      0 < p2 b j s ∧ p2 b j s < 2*b^3 ∧ p1 b j s < 0 ∧ p0 b j s < 0 ∧
      p2 b j s*n^2+p1 b j s*n+p0 b j s = 0 := by
  obtain ⟨j,s,hj,hjHi,hs,hsHi,hR,hU⟩ := tail_indices hb hn hL hr hdvd
  have hQ : p2 b j s*n^2+p1 b j s*n+p0 b j s = 0 := by
    rw [quadratic_eq_tail hR, hU, sub_self, mul_zero]
  obtain ⟨hP1,hP0,hP1Bound,hP0Bound⟩ := tail_coefficient_control hb hj hjHi hs hsHi
  have hn0 : 0 < n := by omega
  have hP2 : 0 < p2 b j s := by
    by_contra! hBad
    have hNonpos := mul_nonpos_of_nonpos_of_nonneg hBad (sq_nonneg n)
    have hNeg := mul_neg_of_neg_of_pos hP1 hn0
    linarith only [hQ,hNonpos,hNeg,hP0]
  have hP2Hi : p2 b j s < 2*b^3 := by
    have hSize := tail_root_scale hb hn hP1Bound hP0Bound hQ
    have hP2N := mul_le_mul_of_nonneg_left hn hP2.le
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2*b^4 by positivity)
    nlinarith only [hSize,hP2N]
  refine ⟨j,s,hj,hjHi,hs,?_,hR,hP2,hP2Hi,hP1,hP0,hQ⟩
  dsimp [bLinear] at hsHi
  omega

/-- The primitive cyclotomic divisibility already bounds the base by the sixth power of its
    deficit from the dominant fifth, without the complement congruences or support conditions. -/
theorem base_lt_twenty_two_deficit_six {b n l : ℤ} (hb : 4 ≤ b) (hL : 0 < l)
    (hr : 4 ≤ n-b-l) (hdvd : (n-b)*n^2+l ∣ n^6-n^5+n^4-n^3+n^2-n+1) :
    n < 22*b^6 := by
  have hb0 : 0 < b := by omega
  by_cases hn : 2*b^4 ≤ n
  · obtain ⟨j,s,hj,hjHi,hs,hsHi,_,hP2,_,_,_,hQ⟩ := exists_tail_quadratic hb hn hL hr hdvd
    have hSlope : j ≤ bSlope b := hjHi
    have hLinear : s ≤ bLinear b+1 := by dsimp [bLinear]; omega
    obtain ⟨_,_,hP1Bound,hP0Bound⟩ := tail_coefficient_control hb hj hSlope hs hLinear
    have hLead := leading_separation hb hj hSlope hP2
    have hn0 : 0 < n := by omega
    have hTop := tail_root_scale hb hn hP1Bound hP0Bound hQ
    have hLeadN := mul_le_mul_of_nonneg_right hLead hn0.le
    have hBN := mul_le_mul_of_nonneg_right (show b ≤ bSlope b by
      dsimp [bSlope]; omega) hn0.le
    apply lt_of_mul_lt_mul_left _ hb0.le
    nlinarith only [hTop,hLeadN,hBN,show 0 < b^7 by positivity]
  · have hB2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) hb 2
    norm_num at hB2
    have hPow := mul_le_mul_of_nonneg_right (show 1 ≤ b^2 by omega)
      (pow_nonneg hb0.le 4)
    nlinarith only [hn,hPow,show 0 < b^6 by positivity]

/-- An integral carry and a root of the exact quadratic reconstruct the cyclotomic divisor. -/
theorem dvd_of_tail_quadratic {b n l j s : ℤ} (hb : 4 ≤ b)
    (hR : (2*b-1)*(n-b-l) = j*(n-b)-(1+(b-1)*b^3)-s)
    (hQ : p2 b j s*n^2+p1 b j s*n+p0 b j s = 0) :
    (n-b)*n^2+l ∣ n^6-n^5+n^4-n^3+n^2-n+1 := by
  let a := bSlope b
  let e := bLinear b
  let f := bConstant b
  let C := baseTail b
  let r := n-b-l
  have ha : 0 < a := by dsimp [a,bSlope]; omega
  have hR' : a*r = j*(n-b)-C-s := hR
  have hTail : (e*r-1)*n+r^2+f*r+C-j*l-s*n^2 = 0 := by
    have hProd := (quadratic_eq_tail hR').symm.trans hQ
    exact (mul_eq_zero.mp hProd).resolve_left (ne_of_gt (sq_pos_of_pos ha))
  change (n-b)*n^2+l ∣ phi n
  refine ⟨n^3+(b-1)*(n^2+b*n+b^2)+r+j, ?_⟩
  rw [deficit_division b n l]
  linear_combination hTail + n^2*hR'

/-- The discriminant equation for the exact quotient quadratic. -/
theorem tail_discriminant_eq_iff {b n j s : ℤ} (hP2 : 0 < p2 b j s) :
    (2*p2 b j s*n+p1 b j s)^2 = (p1 b j s)^2-4*p2 b j s*p0 b j s ↔
      p2 b j s*n^2+p1 b j s*n+p0 b j s = 0 := by
  constructor
  · intro hDisc
    have hMul : 4*p2 b j s*(p2 b j s*n^2+p1 b j s*n+p0 b j s) = 0 := by
      linear_combination hDisc
    exact (mul_eq_zero.mp hMul).resolve_left (ne_of_gt (by positivity))
  · intro hQ
    linear_combination 4*p2 b j s*hQ

end LittleMimir.A066023.DominantDeficit

namespace LittleMimir.A066023.DominantDeficit

private def stride (b : ℤ) : ℤ := (2*b-1)^2
private def offset (b j : ℤ) : ℤ := j^2+(2*b-1)*(b^2-b-1)*j
private def firstIndex (b j : ℤ) : ℤ := max 1 ((offset b j-2*b^3) / stride b + 1)
private def lastIndex (b j : ℤ) : ℤ := min (b^2-b) ((offset b j-1) / stride b)
private def discriminant (b j s : ℤ) : ℤ := (p1 b j s)^2-4*p2 b j s*p0 b j s

private theorem leading_formula (b j s : ℤ) : p2 b j s = offset b j-stride b*s := rfl

private theorem in_index_interval {b j s : ℤ} (hb : 4 ≤ b) (hs : 1 ≤ s)
    (hsHi : s ≤ b^2-b) (hP2 : 0 < p2 b j s) (hP2Hi : p2 b j s < 2*b^3) :
    firstIndex b j ≤ s ∧ s ≤ lastIndex b j := by
  rw [leading_formula] at hP2 hP2Hi
  have hStride : 0 < stride b := by
    unfold stride
    exact sq_pos_of_pos (by omega)
  have hLow : (offset b j-2*b^3) / stride b < s :=
    (Int.ediv_lt_iff_lt_mul hStride).mpr (by nlinarith only [hP2Hi])
  have hHi : s ≤ (offset b j-1) / stride b :=
    (Int.le_ediv_iff_mul_le hStride).mpr (by
      have h : 1 ≤ offset b j-stride b*s := by omega
      nlinarith only [h])
  exact ⟨max_le hs (by omega), le_min hsHi hHi⟩

private def notSquare (discriminant : ℤ) : Bool :=
  decide ((discriminant.toNat.sqrt)^2 ≠ discriminant.toNat)

private def checkRow (b j : ℤ) : Bool :=
  let first := firstIndex b j
  let last := lastIndex b j
  (List.range (last+1-first).toNat).all fun k =>
    notSquare (discriminant b j (first+(k:ℤ)))

/-- Check the finitely many discriminants permitted by the leading-coefficient bound. -/
private def checkDeficit (b : ℕ) : Bool :=
  (List.range (2*b-1)).all fun k => checkRow (b:ℤ) ((k:ℤ)+1)

private theorem not_square_of_check {b : ℕ} {j s : ℤ}
    (hCheck : checkDeficit b = true) (hj : 1 ≤ j) (hjHi : j ≤ 2*(b:ℤ)-1)
    (hs : firstIndex (b:ℤ) j ≤ s) (hsHi : s ≤ lastIndex (b:ℤ) j) :
    ((discriminant (b:ℤ) j s).toNat.sqrt)^2 ≠ (discriminant (b:ℤ) j s).toNat := by
  have hjMem : (j-1).toNat ∈ List.range (2*b-1) := List.mem_range.mpr (by omega)
  have row := (List.all_eq_true.mp hCheck) _ hjMem
  have hjCast : (((j-1).toNat:ℕ):ℤ)+1 = j := by omega
  rw [hjCast] at row
  let lo := firstIndex (b:ℤ) j
  let hi := lastIndex (b:ℤ) j
  have hsMem : (s-lo).toNat ∈ List.range (hi+1-lo).toNat := List.mem_range.mpr (by omega)
  have checked := (List.all_eq_true.mp row) _ hsMem
  have hsCast : lo+(((s-lo).toNat:ℕ):ℤ) = s := by omega
  change notSquare (discriminant (b:ℤ) j (lo+(((s-lo).toNat:ℕ):ℤ))) = true at checked
  rw [hsCast] at checked
  exact of_decide_eq_true checked

/-- A checked row census excludes the entire large-base tail at a fixed deficit. -/
theorem no_tail_of_checked {b : ℕ} {n l : ℤ} (hb : 4 ≤ b) (hCheck : checkDeficit b = true)
    (hn : 2*(b:ℤ)^4 ≤ n) (hl : 0 < l) (hr : 4 ≤ n-(b:ℤ)-l) :
    ¬ ((n-(b:ℤ))*n^2+l ∣ n^6-n^5+n^4-n^3+n^2-n+1) := by
  intro hdvd
  have hb' : 4 ≤ (b:ℤ) := by exact_mod_cast hb
  obtain ⟨j,s,hj,hjHi,hs,hsHi,_,hP2,hP2Hi,_,_,hQ⟩ :=
    exists_tail_quadratic hb' hn hl hr hdvd
  obtain ⟨hSLo,hSHi⟩ := in_index_interval hb' hs hsHi hP2 hP2Hi
  have hNo := not_square_of_check hCheck hj hjHi hSLo hSHi
  have hDisc : (2*p2 (b:ℤ) j s*n+p1 (b:ℤ) j s)^2 = discriminant (b:ℤ) j s :=
    (tail_discriminant_eq_iff hP2).mpr hQ
  apply hNo
  rw [← hDisc]
  let x := 2*p2 (b:ℤ) j s*n+p1 (b:ℤ) j s
  change ((x^2).toNat.sqrt)^2 = (x^2).toNat
  have hCast : (x^2).toNat = x.natAbs^2 := by
    calc
      (x^2).toNat = (x^2).natAbs := by
        apply Int.ofNat.inj
        change ((x^2).toNat:ℤ) = ((x^2).natAbs:ℤ)
        rw [Int.toNat_of_nonneg (sq_nonneg x), Int.natAbs_of_nonneg (sq_nonneg x)]
      _ = x.natAbs^2 := Int.natAbs_pow x 2
  rw [hCast]
  simp only [pow_two, Nat.sqrt_eq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 3000 in
private theorem check_deficits_4_through_51 {b : ℕ} (hb : 4 ≤ b) (hbHi : b ≤ 51) :
    checkDeficit b = true := by
  interval_cases b <;> decide +kernel

/-- For deficits through 51, the large-base tail is entirely excluded by exact
    kernel evaluation of the allowed discriminants. -/
theorem no_tail_of_deficit_4_through_51 {b : ℕ} {n l : ℤ} (hb : 4 ≤ b) (hbHi : b ≤ 51)
    (hn : 2*(b:ℤ)^4 ≤ n) (hl : 0 < l) (hr : 4 ≤ n-(b:ℤ)-l) :
    ¬ ((n-(b:ℤ))*n^2+l ∣ n^6-n^5+n^4-n^3+n^2-n+1) :=
  no_tail_of_checked hb (check_deficits_4_through_51 hb hbHi) hn hl hr

end LittleMimir.A066023.DominantDeficit

namespace OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1_H2_R1

open LittleMimir.A066023.DominantDeficit

private def phi (n : ℤ) : ℤ := n^6 - n^5 + n^4 - n^3 + n^2 - n + 1

private def binary (a l : ℤ) : ℤ :=
  a^6-a^5*l+a^4*l^2-a^3*l^3+a^2*l^4-a*l^5+l^6

private def witness (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => n^2-n+1-t
  | 4 => n^3-n^2+n-1+t
  | 5 => n^2*t-n+1
  | _ => n*t-1

private def jet (n t : ℤ) (i : Fin 7) : ℤ :=
  match i.val with
  | 0 => t
  | 1 => t-1
  | 2 => t+n-1
  | 3 => -(t+n-1)
  | 4 => t+n-1
  | 5 => 1-n
  | _ => n*t-1

private def support (Q : Fin 7 → ℤ) := Finset.univ.filter fun i => Q i ≠ 1

private structure DominantChart (n t A L C c j k : ℤ) (Q : Fin 7 → ℤ) : Prop where
  base : 2≤n
  shift : n<t
  shiftCap : t≤n^2-n
  primeCap : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*n^4
  divides : phi n ∣ t*phi ((n+1)*t-1)
  excludesRamifiedPair : 7 ∣ n+1 → ∀ i j, i.val < j.val → ¬ phi n ∣ 7*witness n t i*witness n t j
  positive : ∀ i, 0<Q i
  assigned : ∀ i, Q i∣witness n t i
  product : (∏ i,Q i)=phi n
  disjoint : ∀ i j, i ≠ j → IsCoprime (Q i) (Q j)
  separatesWitnesses : ∀ i j, i ≠ j → IsCoprime (Q i) (witness n t j)
  cofactor : ∃ b : ℤ, 0<b ∧ (∏ i ∈ support Q,witness n t i)=phi n*b ∧
    b ≡ (n+1)*(∏ i ∈ support Q,jet n t i) [ZMOD n^2]
  largest : n^3<Q 5
  complementarySupport : 3≤((support Q).erase 5).card
  lowerCarry : 0<L
  carryDifference : 4≤A-L
  carryDeficit : A+4≤n
  primitiveCarry : IsCoprime A L
  complement : (∏ i ∈ Finset.univ.erase (5 : Fin 7),Q i)=A*n^2+L
  complementLo : n^2 < A*n^2+L
  complementHi : A*n^2+L≤n^3-n^2+n-1
  carryL : n^2*t-n+1=Q 5*L
  carryA : n^4-n^3+n^2-n+1-t=Q 5*A
  lowerCubic : A*n^2+L≤n*L^3-A^3
  height : n*A<L^3
  lowerL : n<L^2
  quotientPositive : 0<c
  cubic : c*(A*n^2+L)=n*L^3-A^3
  firstIndex : 1≤j ∧ j≤2*(A-L) ∧ j*(n+1)<(2*(A-L)+1)*A
  secondIndex : (A-L)^2≤k ∧ j*k<(2*(A-L)+1)*(A-L)^2
  linearIndex : j*(n+1)=A^2-A*L+L^2-n*c
  integralIndex : (A-L)^2*n=k*A+c
  quotientHeight : c*n<A^2 ∧ c<A
  binaryPositive : 0<C
  binaryEq : binary A L=(A*n^2+L)*C
  binaryLo : A^5<2*(n^2+1)*C
  binaryHi : n^2*C<A^5
  binaryResidues : A∣C-L^5 ∧ L∣n^2*C-A^5 ∧ A+L∣(n^2-1)*C-7*A^5


private theorem ramified_indices {n A L c j k : ℤ}
    (hN : (7:ℤ)∣n+1) (hSum : (7:ℤ)∣A+L) (hAL : IsCoprime A L)
    (hJ : j*(n+1)=A^2-A*L+L^2-n*c)
    (hK : (A-L)^2*n=k*A+c) :
    ((n-A:ℤ):ZMod 7)≠-1 ∧ (c:ZMod 7)=-3*(A:ZMod 7)^2 ∧
      (k:ZMod 7)=-(A:ZMod 7) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hN' := (ZMod.intCast_zmod_eq_zero_iff_dvd (n+1) 7).mpr hN
  push_cast at hN'
  have hn : (n:ZMod 7)=-1 := eq_neg_of_add_eq_zero_left hN'
  have hSum' := (ZMod.intCast_zmod_eq_zero_iff_dvd (A+L) 7).mpr hSum
  push_cast at hSum'
  have hl : (L:ZMod 7)=-(A:ZMod 7) := eq_neg_of_add_eq_zero_right hSum'
  have ha : (A:ZMod 7)≠0 := by
    intro hZero
    obtain ⟨v,w,h⟩ := hAL
    have h' := congrArg (fun a : ℤ => (a:ZMod 7)) h
    push_cast at h'
    rw [hl,hZero,neg_zero,mul_zero,mul_zero,zero_add] at h'
    exact (zero_ne_one : (0:ZMod 7)≠1) h'
  have hc : (c:ZMod 7)=-3*(A:ZMod 7)^2 := by
    have h := congrArg (fun a : ℤ => (a:ZMod 7)) hJ
    push_cast at h
    rw [hn,hl] at h
    linear_combination -h
  have hk : (k:ZMod 7)=-(A:ZMod 7) := by
    have h := congrArg (fun a : ℤ => (a:ZMod 7)) hK
    push_cast at h
    rw [hn,hl,hc] at h
    have hp : ((k:ZMod 7)+A)*(A:ZMod 7)=0 := by linear_combination -h
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hp).resolve_right ha)
  refine ⟨?_,hc,hk⟩
  intro hb
  push_cast at hb
  rw [hn] at hb
  apply ha
  linear_combination -hb

/-- The ramified complementary divisor below the fixed-deficit threshold. -/
def H1 : Prop :=
  ∀ (n t A L C c j k r : ℤ) (Q : Fin 7 → ℤ) (i : Fin 7),
    DominantChart n t A L C c j k Q →
    0<r → A*n^2+L=7*r → IsCoprime r (7*(n+1)*(A+L)) → IsCoprime C 7 →
    (7:ℤ)∣n+1 → (7:ℤ)∣A+L → i≠5 → (7:ℤ)∣Q i →
    (t:ZMod 7)=(i.val:ZMod 7) → (∀ k : Fin 7, k≠i → ¬(7:ℤ)∣Q k) →
    ((n-A:ℤ):ZMod 7)≠-1 → (c:ZMod 7)=-3*(A:ZMod 7)^2 →
    (k:ZMod 7)=-(A:ZMod 7) →
    n<22*(n-A)^6 → n<2*(n-A)^4 → False

/-- The ramified complementary divisor in the quadratic range.
The exact discriminant check forces its deficit to be at least 52. -/
def H2 : Prop :=
  ∀ (n t A L C c j k r : ℤ) (Q : Fin 7 → ℤ) (i : Fin 7),
    DominantChart n t A L C c j k Q →
    0<r → A*n^2+L=7*r → IsCoprime r (7*(n+1)*(A+L)) → IsCoprime C 7 →
    (7:ℤ)∣n+1 → (7:ℤ)∣A+L → i≠5 → (7:ℤ)∣Q i →
    (t:ZMod 7)=(i.val:ZMod 7) → (∀ k : Fin 7, k≠i → ¬(7:ℤ)∣Q k) →
    ((n-A:ℤ):ZMod 7)≠-1 → (c:ZMod 7)=-3*(A:ZMod 7)^2 →
    (k:ZMod 7)=-(A:ZMod 7) →
    n<22*(n-A)^6 → 2*(n-A)^4≤n → 52≤n-A → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro hSmall hLarge
  unfold OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1.H2
  intro n t A L C c j k r Q i chart hR0 hR hRC hC hN hSum hi5 hi7 hLabel hUnique
  have localChart : DominantChart n t A L C c j k Q := by
    cases chart
    constructor <;> assumption
  obtain ⟨hb7,hc7,hk7⟩ := ramified_indices hN hSum localChart.primitiveCarry
    localChart.linearIndex localChart.integralIndex
  have hFactor : phi n=Q 5*(A*n^2+L) := by
    rw [← localChart.product, ← localChart.complement]
    exact (Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ 5)).symm
  let b := n-A
  have hb : 4≤b := by dsimp [b]; linarith only [localChart.carryDeficit]
  have hAb : n-b=A := by dsimp [b]; ring
  have hGap : 4≤n-b-L := by rw [hAb]; exact localChart.carryDifference
  have hdvd : (n-b)*n^2+L ∣ n^6-n^5+n^4-n^3+n^2-n+1 := by
    rw [hAb]
    exact ⟨Q 5, hFactor.trans (mul_comm _ _)⟩
  have hBound := base_lt_twenty_two_deficit_six hb localChart.lowerCarry hGap hdvd
  by_cases hn : n<2*b^4
  · exact hSmall n t A L C c j k r Q i localChart hR0 hR hRC hC hN hSum hi5 hi7 hLabel
      hUnique hb7 hc7 hk7 hBound hn
  · have hTail : 2*b^4≤n := le_of_not_gt hn
    have hbLarge : 52≤b := by
      by_contra! hbSmall
      have hCast : (b.toNat:ℤ)=b := Int.toNat_of_nonneg (by omega)
      have hbLoNat : 4≤b.toNat := by omega
      have hbHiNat : b.toNat≤51 := by omega
      have hNo := @no_tail_of_deficit_4_through_51 b.toNat n L hbLoNat hbHiNat
      rw [hCast] at hNo
      exact hNo hTail localChart.lowerCarry hGap hdvd
    exact hLarge n t A L C c j k r Q i localChart hR0 hR hRC hC hN hSum hi5 hi7 hLabel
      hUnique hb7 hc7 hk7 hBound hTail hbLarge

end OMA.R_oeis_a066023_R1_H1_R1_H2_R1_H3_R1_H2_R1
