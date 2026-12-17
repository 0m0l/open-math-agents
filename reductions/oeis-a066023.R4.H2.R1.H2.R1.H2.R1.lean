import OMAReductions.R_oeis_a066023_R4_H2_R1_H2_R1
import Mathlib

namespace A066023.NearOne

private theorem upper_gap {n c e : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (hcn : c ≤ n)
    (he : 0 < e) (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : e^2-c^3 < e := by
  have hle := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le hcn 2) he.le
  have hnE := mul_pos (by omega : 0<n) he
  have hprod : n^2*(e^2-c^3)<n^2*e := by nlinarith only [hle, hnE, hnorm]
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

private theorem upper_center {n c e x err : ℤ} (hn : 1 ≤ n) (hc : 0 < c) (hcn : c ≤ n)
    (he : 0 < e) (_hx : 0 < x) (hErr : 0 < err) (hErrHi : err < 2*x)
    (hCube : 4*c^3=x^2+err) (hpos : c^3 < e^2)
    (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : 2*e=x+1 := by
  have hgap := upper_gap hn hc hcn he hnorm
  have hLo : x < 2*e := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0≤2*e by omega) h 2
    nlinarith only [hs, hCube, hErr, hpos]
  have hHi : 2*e ≤ x+1 := by
    by_contra! h
    have hprod := mul_nonneg (show 0 ≤ 2*e-x-2 by omega) (show 0 ≤ 2*e+x by omega)
    nlinarith only [hprod, hErrHi, hCube, hgap]
  omega

/-- The upper chart excludes coefficients one away from a square once the
square root is at least three for the plus sign and four for the minus sign. -/
theorem no_large_upper {a s n c e d : ℤ} (ha : 4≤a) (hs : s=1 ∨ s= -1)
    (hcEq : c=a^2+s) (hc : 0<c) (hcn : c≤n) (he : 0<e) (hpos : c^3<e^2)
    (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) (hcarry : c*d=n*e+1) : False := by
  obtain ⟨hx,hErr,hErrHi,hCube⟩ := centers (by omega : 2≤a) hs hcEq
  have hform := upper_center (by omega : 1≤n) hc hcn he hx hErr hErrHi hCube hpos hnorm
  have hE : 2*e=a*(2*c+s)+1 := by rw [hcEq]; nlinarith only [hform]
  have hstep : 2*c*d=n*(a*(2*c+s)+1)+2 := by
    linear_combination 2*hcarry+n*hE
  rcases hs with rfl | rfl
  · have hnPos : 0<n := by omega
    have hnorm' : n^2*(e^2-c^3)<c^2*e := by
      nlinarith only [hnorm, mul_pos hnPos he]
    have hw : 4*(e^2-c^3)=4*a^3-3*a^2+6*a-3 := by
      have hSq := congrArg (fun t : ℤ => t^2) hform
      linear_combination hSq-hCube
    have hpoly : 0<5*a^6-10*a^5+4*a^4-16*a^3-7*a^2-6*a-2 := by
      have ha3 : 0≤a-3 := by omega
      have h : 5*a^6-10*a^5+4*a^4-16*a^3-7*a^2-6*a-2 =
          1024+3192*(a-3)+3440*(a-3)^2+1832*(a-3)^3+529*(a-3)^4+80*(a-3)^5+5*(a-3)^6 := by
        ring
      rw [h]
      positivity
    have hlarge : c^2*e < (c+a-1)^2*(e^2-c^3) := by
      rw [hcEq]
      have hId :
          4*((a^2+a)^2*(e^2-c^3)-(a^2+1)^2*e) =
            5*a^6-10*a^5+4*a^4-16*a^3-7*a^2-6*a-2 := by
        linear_combination (a^2+a)^2*hw-2*(a^2+1)^2*hform
      rw [hcEq] at hId
      nlinarith only [hId, hpoly]
    have htop : n<c+a-1 := by
      by_contra! ht
      have hsquare := pow_le_pow_left₀ (show 0≤c+a-1 by omega) ht 2
      have hprod := mul_le_mul_of_nonneg_right hsquare (sub_nonneg.mpr hpos.le)
      nlinarith only [hprod, hlarge, hnorm']
    let q := (1-a)*2*d-n*(2*a*(1-a)-1)
    have hq : 2*(n+1-a)=c*q := by
      dsimp [q]
      linear_combination -(1-a)*hstep-n*hcEq
    have hlow : c<2*(n+1-a) := by nlinarith only [hcn, hcEq, sq_nonneg (a-1)]
    have hhigh : 2*(n+1-a)<2*c := by omega
    have hl : c*1<c*q := by rw [mul_one,← hq]; exact hlow
    have hh : c*q<c*2 := by rw [← hq]; nlinarith only [hhigh]
    have hqLo := lt_of_mul_lt_mul_left hl hc.le
    have hqHi := lt_of_mul_lt_mul_left hh hc.le
    omega
  · have hdvd : a-1 ∣ (2:ℤ) := by
      refine ⟨2*(a+1)*d-2*n*a*(a+1)+n,?_⟩
      linear_combination -hstep+(2*d-2*n*a)*hcEq
    have := Int.le_of_dvd (by decide : (0:ℤ)<2) hdvd
    omega

private theorem sqrt_bracket {b : ℤ} (hb : 0≤b) :
    0≤Int.sqrt b ∧ (Int.sqrt b)^2≤b ∧ b<(Int.sqrt b+1)^2 := by
  have hCast : (b.toNat : ℤ)=b := Int.toNat_of_nonneg hb
  refine ⟨Int.sqrt_nonneg b, ?_, ?_⟩
  · rw [← hCast, Int.sqrt_natCast]
    exact_mod_cast Nat.sqrt_le' b.toNat
  · rw [← hCast, Int.sqrt_natCast]
    exact_mod_cast (show b.toNat < (b.toNat.sqrt+1)^2 by
      simpa only [pow_two, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt b.toNat)

private theorem upper_ceiling {n c e : ℤ} (hn : 1≤n) (hc : 0<c) (hcn : c≤n) (he : 0<e)
    (hpos : c^3<e^2) (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) :
    e=Int.sqrt (c^3)+1 := by
  let r := Int.sqrt (c^3)
  obtain ⟨hr,hLo,hHi⟩ := sqrt_bracket (show 0≤c^3 by positivity)
  change 0≤r at hr
  change r^2≤c^3 at hLo
  change c^3<(r+1)^2 at hHi
  have hGap := upper_gap hn hc hcn he hnorm
  have hEl : r<e := by
    by_contra! h
    have hp := pow_le_pow_left₀ he.le h 2
    linarith only [hp,hLo,hpos]
  have hEh : e≤r+1 := by
    by_contra! h
    have hp := mul_le_mul (show r+1≤e by omega) (show r+1≤e-1 by omega)
      (show 0≤r+1 by omega) he.le
    nlinarith only [hp,hGap,hHi]
  change e=r+1
  omega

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

/-- The upper chart has no positive coordinates if its second carry is one
away from a square and no larger than the base. -/
theorem no_upper {a s n c e d : ℤ} (ha : 1≤a) (hs : s=1 ∨ s= -1)
    (hcEq : c=a^2+s) (hc : 0<c) (hcn : c≤n) (he : 0<e) (hpos : c^3<e^2)
    (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) (hcarry : c*d=n*e+1) : False := by
  by_cases haLarge : 4≤a
  · exact no_large_upper haLarge hs hcEq hc hcn he hpos hnorm hcarry
  · have hE := upper_ceiling (by omega) hc hcn he hpos hnorm
    have hScale : c*(e*d-n*c^2)=n*(e^2-c^3)+e := by linear_combination e*hcarry
    have hDisc : (n*(e^2-c^3)+e)^2=c^2*(c+(e^2-c^3)*e) := by
      linear_combination -(e^2-c^3)*hnorm
    have hSq := sqrt_eq_of_scale hc hScale hDisc
    exact (bounded ha (by omega) hs hc hcEq).1 (hE ▸ hSq)

end A066023.NearOne

namespace A066023.ComplementFirstCarry

/-- For a nonsquare second carry at or below the base, the first carry
deficit is the unique positive integer immediately above its square root. -/
theorem exact_deficit {n A m d c e : ℤ} (hn : 2 ≤ n) (hA₀ : 0 < A)
    (hA : A < n^2) (hm : 0 < m) (ht : m < n^3) (hd : 0 < d)
    (hc : 0 < c) (hcN : c ≤ n) (he : 0 < e)
    (hquad : e=d^2-c*n^2)
    (hnorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1)
    (hcarry : A*d+m=(n^2-A)*n^3)
    (hnot : ∀ q : ℤ, c ≠ q^2) :
    (n^2-A-1)^2 < c ∧ c < (n^2-A)^2 := by
  have hnPos : 0 < n := by omega
  have hnE := mul_pos hnPos he
  have hcSq := pow_le_pow_left₀ hc.le hcN 2
  have hcCube := pow_le_pow_left₀ hc.le hcN 3
  have hscale := mul_le_mul_of_nonneg_right hcSq he.le
  have hscaled : n^2*(e^2-c^3) < n^2*e := by
    nlinarith only [hnorm, hscale, hnE]
  have hband := lt_of_mul_lt_mul_left hscaled (sq_nonneg n)
  have heBound : e < n^2 := by
    by_contra! h
    have hmono := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ e+n^2-1 by have := sq_nonneg n; omega)
    have hnGrowth := mul_nonneg (show 0 ≤ n-2 by omega) (show 0 ≤ n+1 by omega)
    have hnPower := mul_nonneg (sq_nonneg n) (show 0 ≤ n^2-n-1 by nlinarith only [hnGrowth])
    nlinarith only [hmono, hnPower, hband, hcCube]
  let a := n^2-A
  have ha : 0 < a := sub_pos.mpr hA
  have hAsum : A+a=n^2 := by dsimp [a]; ring
  have hAd : A*d+m=a*n^3 := hcarry
  have hupper : c ≤ a^2 := by
    by_contra! h
    have hnext : a^2+1 ≤ c := by omega
    have hleft : (a^2+1)*n^2 < d^2 := by
      have := mul_le_mul_of_nonneg_right hnext (sq_nonneg n)
      nlinarith only [this, hquad, he]
    have hpow := pow_lt_pow_left₀ (show A*d < a*n^3 by linarith) (show 0 ≤ A*d by positivity)
      (by decide : 2 ≠ 0)
    have hleft' := mul_lt_mul_of_pos_left hleft (pow_pos hA₀ 2)
    have hcancel : (A^2*(a^2+1))*n^2 < (a^2*n^4)*n^2 := by
      nlinarith only [hpow, hleft']
    have hbad := lt_of_mul_lt_mul_right hcancel (sq_nonneg n)
    have haTwice : 2*a ≤ n := by nlinarith only [sq_nonneg (a-1), hnext, hcN]
    have haProd := mul_le_mul haTwice (hnext.trans hcN)
      (show 0 ≤ a^2+1 by positivity) hnPos.le
    have hnonneg := mul_nonneg (show 0 ≤ n^2-2*a*(a^2+1) by nlinarith only [haProd]) (sq_nonneg n)
    have hpos : 0 < a^2*(a^2+1) := by positivity
    have hre : A^2*(a^2+1)-a^2*n^4 = n^2*(n^2-2*a*(a^2+1))+a^2*(a^2+1) := by
      rw [show A=n^2-a by omega]
      ring
    nlinarith only [hbad, hnonneg, hpos, hre]
  have hlower : (a-1)^2 ≤ c := by
    have hlarge := mul_lt_mul_of_pos_right hA hd
    have hcancel : ((a-1)*n)*n^2 < d*n^2 := by nlinarith only [hlarge, hAd, ht]
    have hstep := lt_of_mul_lt_mul_right hcancel (sq_nonneg n)
    have hsq := pow_lt_pow_left₀ hstep (mul_nonneg (show 0 ≤ a-1 by omega) hnPos.le)
      (by decide : 2 ≠ 0)
    by_contra! h
    have hscale := mul_le_mul_of_nonneg_right (show c+1 ≤ (a-1)^2 by omega) (sq_nonneg n)
    nlinarith only [hscale, hsq, heBound, hquad]
  exact ⟨lt_of_le_of_ne hlower (Ne.symm (hnot (a-1))), lt_of_le_of_ne hupper (hnot a)⟩

end A066023.ComplementFirstCarry

namespace A066023.SquareCarryPivot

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

/-- The norm forces the square-root offset to be less than `c²/n²`. -/
private theorem offset_bound {n c e : ℤ} (hn : 0 < n) (hc : 0 < c) (he : 0 < e)
    (hAbove : c^3 < e^2) (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) :
    0 ≤ e-cubicFloor c-1 ∧ (e-cubicFloor c-1)*n^2 < c^2 := by
  obtain ⟨hR₀, hRLo, hRHi⟩ := cubic_floor_bounds hc
  have hOff : 0 ≤ e-cubicFloor c-1 := by
    by_contra! h
    have hSquare := pow_le_pow_left₀ he.le (show e≤cubicFloor c by omega) 2
    linarith only [hSquare,hRLo,hAbove]
  have hBelow : e*(e-cubicFloor c-1) < e^2-c^3 := by
    have hMargin := mul_nonneg hOff (show 0 ≤ cubicFloor c+1 by omega)
    nlinarith only [hMargin,hRHi]
  have hL := mul_le_mul_of_nonneg_left hBelow.le (sq_nonneg n)
  have hR : n^2*(e^2-c^3)<c^2*e := by
    have hCross := mul_nonneg hn.le he.le
    nlinarith only [hCross,hNorm]
  have hCancel : (e-cubicFloor c-1)*n^2*e < c^2*e := by
    nlinarith only [hL,hR]
  exact ⟨hOff,lt_of_mul_lt_mul_right hCancel he.le⟩

/-- For every fixed coefficient, this closed interval lists every possible
integer residue above the cubic square root at bases at least `base`. -/
private theorem fixed_coefficient_window {n c e base : ℤ} (hBase : 0 < base) (hLe : base ≤ n)
    (hc : 0 < c) (he : 0 < e) (hAbove : c^3 < e^2)
    (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) :
    cubicFloor c+1 ≤ e ∧ e ≤ cubicFloor c+1+(c^2-1)/base^2 := by
  obtain ⟨hLo, hHi⟩ := offset_bound (hBase.trans_le hLe) hc he hAbove hNorm
  have hSq := pow_le_pow_left₀ hBase.le hLe 2
  have hL := mul_le_mul_of_nonneg_left hSq hLo
  have hInt : (e-cubicFloor c-1)*base^2 ≤ c^2-1 := by
    have h := hL.trans_lt hHi
    omega
  have hBound := Int.le_ediv_of_mul_le (show 0 < base^2 by positivity) hInt
  omega

/-- A square cubic coefficient forces the coefficient above the base. -/
private theorem square_cubic_gap {n c e b : ℤ} (he : 0 < e) (hb : 0 ≤ b)
    (hSquare : c^3=b^2) (hAbove : c^3 < e^2)
    (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) : n^2+2*n < c^2 := by
  have hEB : b < e := by
    by_contra! h
    have hSq := pow_le_pow_left₀ he.le h 2
    linarith only [hSquare,hAbove,hSq]
  have hMargin := mul_nonneg (show 0≤e-b-1 by omega) (show 0≤e+b by omega)
  have hW : e ≤ e^2-c^3 := by nlinarith only [hMargin,hSquare,hb]
  have hL := mul_le_mul_of_nonneg_left hW (sq_nonneg n)
  have hProd : (n^2+2*n)*e < c^2*e := by nlinarith only [hL,hNorm]
  exact lt_of_mul_lt_mul_right hProd he.le

/-- When the coefficient lies at or below the base, the residue is uniquely
the ceiling of its nonsquare cubic square root. -/
private theorem unique_e_below_base {n c e : ℤ} (hn : 0 < n) (hc : 0 < c) (he : 0 < e)
    (hLe : c ≤ n) (hAbove : c^3 < e^2)
    (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) :
    e=cubicFloor c+1 ∧ (cubicFloor c)^2<c^3 := by
  obtain ⟨hLo,hHi⟩ := offset_bound hn hc he hAbove hNorm
  obtain ⟨hR₀,hRLo,_⟩ := cubic_floor_bounds hc
  have hSq := pow_le_pow_left₀ hc.le hLe 2
  constructor
  · by_contra! h
    have hPos : 1 ≤ e-cubicFloor c-1 := by omega
    have hh := mul_le_mul_of_nonneg_right hPos (sq_nonneg n)
    nlinarith only [hh,hHi,hSq]
  · by_contra! h
    have hGap := square_cubic_gap he hR₀ (le_antisymm h hRLo) hAbove hNorm
    linarith only [hGap,hSq,hn]

private theorem norm_discriminant {n c e : ℤ}
    (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1) :
    (n*(e^2-c^3)+e)^2=c^2*(c+(e^2-c^3)*e) := by
  linear_combination -(e^2-c^3)*hNorm

/-- The carry gives the integral point on the coefficient's elliptic curve
and the exact linear numerator recovering the base. -/
private theorem elliptic_coordinate {n c e d : ℤ} (hn : 0 < n) (hc : 0 < c) (he : 0 < e)
    (hAbove : c^3 < e^2) (hNorm : n^2*(c^3-e^2)=(2*n-c^2)*e+1)
    (hCarry : c*d=n*e+1) :
    0 < e*d-n*c^2 ∧ (e*d-n*c^2)^2=e^3-c^3*e+c ∧
      c*(e*d-n*c^2)=n*(e^2-c^3)+e := by
  have hScale : c*(e*d-n*c^2)=n*(e^2-c^3)+e := by linear_combination e*hCarry
  have hPos : 0 < e*d-n*c^2 := by
    have h : 0 < c*(e*d-n*c^2) := by
      rw [hScale]
      exact add_pos (mul_pos hn (sub_pos.mpr hAbove)) he
    exact pos_of_mul_pos_right h hc.le
  have hSquare : c^2*(e*d-n*c^2)^2=c^2*(e^3-c^3*e+c) := calc
    c^2*(e*d-n*c^2)^2 = (c*(e*d-n*c^2))^2 := by ring
    _ = c^2*(c+(e^2-c^3)*e) := by rw [hScale, norm_discriminant hNorm]
    _ = c^2*(e^3-c^3*e+c) := by ring
  exact ⟨hPos,mul_left_cancel₀ (by positivity : c^2≠0) hSquare,hScale⟩

end A066023.SquareCarryPivot

namespace OMA.R_oeis_a066023_R4_H2_R1_H2_R1_H2_R1

open A066023.SquareCarryPivot

private structure Chart (n A L D m : ℕ) : Prop where
  base : 1<n
  carryLower : n+2≤A
  carryUpper : A<n^2
  residuePositive : 0<L
  residueUpper : L<A
  primitive : A.Coprime L
  nondivisible : ¬ n∣m
  leftCarry : A*D+m=n^5
  rightCarry : L*D=m*n^2+1
  complementLower : n^3<D
  complementUpper : D<n^4
  homogeneous : (A*n^2+L)∣A^7+L^7
  aboveBase : n < m
  belowCube : m < n^3
  original : (n^7+1)∣(m^7+1)

private structure Shifted (n A D : ℕ) (d c e : ℤ) : Prop where
  shiftPositive : 0<d
  quotientPositive : 0<c
  residuePositive : 0<e
  shift : (D:ℤ)=(n:ℤ)^3+d
  division : (n:ℤ)*d^2+1=c*(D:ℤ)
  quadratic : e=d^2-c*(n:ℤ)^2
  firstCarry : (n:ℤ)*e+1=c*d
  norm : (n:ℤ)^2*(c^3-e^2)=(2*(n:ℤ)-c^2)*e+1
  quotientRange : 2*(n:ℤ)<c^2
  normDirection : c^3<e^2
  complementGap : (n:ℤ)^9<d^7
  carryGap : (n:ℤ)^2<128*((n:ℤ)^2-(A:ℤ))^7

private structure Coordinate (n : ℕ) (d c e z : ℤ) : Prop where
  expression : z=e*d-(n:ℤ)*c^2
  positive : 0<z
  ellipticCurve : z^2=e^3-c^3*e+c
  recoverBase : c*z=(n:ℤ)*(e^2-c^3)+e

/-- For a nonsquare coefficient at or below the base, the positive residue
is uniquely the first integer above the cubic square root. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ) (d c e z : ℤ), Chart n A L D m → Shifted n A D d c e →
    (∀ q : ℤ, c ≠ q^2) → c≤(n:ℤ) → e=Int.sqrt (c^3)+1 →
    ((n:ℤ)^2-A-1)^2<c → c<((n:ℤ)^2-A)^2 →
    (∀ a : ℤ, 1 ≤ a → c ≠ a^2-1 ∧ c ≠ a^2+1) → Coordinate n d c e z → False

/-- Above the base, the norm bounds the full interval for the positive
residue and preserves the elliptic coordinate. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ) (d c e z : ℤ), Chart n A L D m → Shifted n A D d c e →
    (∀ q : ℤ, c ≠ q^2) → (n:ℤ)<c →
    Int.sqrt (c^3)+1≤e → e≤Int.sqrt (c^3)+1+(c^2-1)/(n:ℤ)^2 →
    Coordinate n d c e z → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1_H2_R1.H2 := by
  intro low high
  unfold OMA.R_oeis_a066023_R4_H2_R1_H2_R1.H2
  intro n A L D m d c e parentChart parentShifted nonsquare
  have chart : Chart n A L D m := by
    cases parentChart
    constructor <;> assumption
  have shifted : Shifted n A D d c e := by
    cases parentShifted
    constructor <;> assumption
  have hn : 0<(n:ℤ) := by
    have hnNat := chart.base
    exact_mod_cast (show 0<n by omega)
  let z := e*d-(n:ℤ)*c^2
  obtain ⟨hz,hcurve,hrecover⟩ := elliptic_coordinate hn shifted.quotientPositive
    shifted.residuePositive shifted.normDirection shifted.norm shifted.firstCarry.symm
  have coordinate : Coordinate n d c e z := ⟨rfl,hz,hcurve,hrecover⟩
  by_cases hc : c≤(n:ℤ)
  · have hnTwo : (2:ℤ) ≤ n := by
      have h := chart.base
      exact_mod_cast (show 2≤n by omega)
    have haPos : 0 < (A:ℤ) := by
      have h := chart.carryLower
      exact_mod_cast (show 0<A by omega)
    have haCap : (A:ℤ) < (n:ℤ)^2 := by exact_mod_cast chart.carryUpper
    have hmPos : 0 < (m:ℤ) := by
      have h := chart.aboveBase
      exact_mod_cast (show 0 < m by omega)
    have hmCap : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast chart.belowCube
    have hleft : (A:ℤ)*(D:ℤ)+m=(n:ℤ)^5 := by exact_mod_cast chart.leftCarry
    have hfirst : (A:ℤ)*d+m=((n:ℤ)^2-A)*(n:ℤ)^3 := by
      rw [shifted.shift] at hleft
      linear_combination hleft
    obtain ⟨hLower,hUpper⟩ := A066023.ComplementFirstCarry.exact_deficit
      hnTwo haPos haCap hmPos hmCap shifted.shiftPositive shifted.quotientPositive hc
      shifted.residuePositive shifted.quadratic shifted.norm hfirst nonsquare
    have hNearest : ∀ a : ℤ, 1 ≤ a → c ≠ a^2-1 ∧ c ≠ a^2+1 := by
      intro a ha
      constructor
      · intro hEq
        have hC : c=a^2+ -1 := by omega
        exact A066023.NearOne.no_upper ha (Or.inr rfl) hC shifted.quotientPositive hc
          shifted.residuePositive shifted.normDirection shifted.norm shifted.firstCarry.symm
      · intro hEq
        exact A066023.NearOne.no_upper ha (Or.inl rfl) hEq shifted.quotientPositive hc
          shifted.residuePositive shifted.normDirection shifted.norm shifted.firstCarry.symm
    exact low n A L D m d c e z chart shifted nonsquare hc
      (unique_e_below_base hn shifted.quotientPositive shifted.residuePositive hc
        shifted.normDirection shifted.norm).1 hLower hUpper hNearest coordinate
  · obtain ⟨hl,hh⟩ := fixed_coefficient_window hn le_rfl shifted.quotientPositive
      shifted.residuePositive shifted.normDirection shifted.norm
    exact high n A L D m d c e z chart shifted nonsquare (lt_of_not_ge hc) hl hh coordinate

end OMA.R_oeis_a066023_R4_H2_R1_H2_R1_H2_R1
