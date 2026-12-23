import OMAReductions.R_oeis_a066023_R4_H2_R1

namespace A066023.SmallReflectedNorm

/-- The reflected norm forces the base and both carries into fixed finite
ranges in the smaller carry regime. -/
theorem finite_bounds {n c e : ℤ} (hn : 2 ≤ n) (hc : 0 < c) (he : 0 < e)
    (hOrder : c^2 ≤ 2*n) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) :
    c < 17 ∧ e < 65 ∧ n < 128 ∧ c^3 < e^2 ∧ e^2 < c^3+e ∧ n < 2*e := by
  have hn₀ : 0 < n := by omega
  have he₁ : 1 ≤ e := by omega
  have hnSq : 1 < n^2 := by
    have h := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hn 2
    norm_num at h
    omega
  let w : ℤ := e^2-c^3
  have hBalance : n^2*w=(2*n-c^2)*e-1 := by
    dsimp [w]
    linear_combination -hNorm
  have hR₀ := mul_nonneg (sub_nonneg.mpr hOrder) he.le
  have hW₀ : 0 ≤ w := by
    by_contra! h
    have hSmall := mul_le_mul_of_nonneg_left (show w≤ -1 by omega) (sq_nonneg n)
    nlinarith only [hSmall,hBalance,hR₀,hnSq]
  have hW : 0 < w := by
    by_contra! h
    have hZero : w=0 := by omega
    have hProduct : (2*n-c^2)*e=1 := by
      rw [hZero, mul_zero] at hBalance
      omega
    have hFactor : 0 < 2*n-c^2 := by
      by_contra! hNot
      have hNonpos := mul_nonpos_of_nonpos_of_nonneg hNot he.le
      omega
    have hE : e=1 := by
      have hLe := mul_le_mul_of_nonneg_right (show 1≤2*n-c^2 by omega) he.le
      nlinarith only [hProduct,hLe,he₁]
    have hCube : c^3=1 := by
      dsimp [w] at hZero
      rw [hE] at hZero
      norm_num at hZero
      omega
    have hC : c=1 := by
      by_contra hNe
      have hBig := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) (show 2≤c by omega) 3
      norm_num at hBig
      omega
    rw [hC,hE] at hProduct
    norm_num at hProduct
    omega
  have hUpper : n^2*w < n*(2*e) := by
    have hCross := mul_nonneg (sq_nonneg c) he.le
    nlinarith only [hCross,hBalance]
  have hWTwice : n*w < 2*e := by
    apply lt_of_mul_lt_mul_left _ hn₀.le
    nlinarith only [hUpper]
  have hWE : w<e := by
    have h := mul_le_mul_of_nonneg_right hn hW.le
    linarith only [h,hWTwice]
  have hNE : n<2*e := by
    have h := mul_le_mul_of_nonneg_left (show 1≤w by omega) (sq_nonneg n)
    apply lt_of_mul_lt_mul_left _ hn₀.le
    nlinarith only [h,hUpper]
  have hFour : c^2<4*e := by linarith only [hOrder,hNE]
  have hC : c<17 := by
    by_contra! hBig
    have hPositive := mul_pos (sub_pos.mpr hFour)
      (show 0<4*e+c^2-4 by nlinarith only [he₁,sq_pos_of_pos hc])
    have hPoly : 0 ≤ c^2*(c-17)*(c+1) := by positivity
    have hConst := mul_nonneg (sq_nonneg c) (by decide : (0:ℤ) ≤ 13)
    dsimp [w] at hWE
    nlinarith only [hPositive,hPoly,hConst,hWE]
  have hCub : c^3≤4096 := by
    have h := pow_le_pow_left₀ hc.le (show c≤16 by omega) 3
    norm_num at h
    exact h
  have hE : e<65 := by
    by_contra! hBig
    have hBigProd := mul_le_mul hBig (show 64≤e-1 by omega)
      (by decide : (0:ℤ) ≤ 64) he.le
    dsimp [w] at hWE
    nlinarith only [hBigProd,hWE,hCub]
  exact ⟨hC,hE,by omega,by dsimp [w] at hW; omega,by dsimp [w] at hWE; omega,hNE⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bounded_check : ∀ c : Fin 17, ∀ e : Fin 65,
    0 < c.val → 0 < e.val → c.val^3 < e.val^2 → e.val^2 < c.val^3+e.val →
    ∀ n : Fin 128, 2 ≤ n.val → c.val^2 ≤ 2*n.val → n.val < 2*e.val →
      n.val^2*c.val^3+2*n.val*e.val ≠ n.val^2*e.val^2+c.val^2*e.val+1 := by
  decide +kernel

/-- No positive integral solution to the reflected norm is possible when
the second carry has square at most twice the base. -/
theorem exclude {n c e : ℤ} (hn : 2 ≤ n) (hc : 0 < c) (he : 0 < e)
    (hOrder : c^2 ≤ 2*n) (hNorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1) : False := by
  obtain ⟨hC,hE,hN,hW,hWE,hNE⟩ := finite_bounds hn hc he hOrder hNorm
  let i : Fin 17 := ⟨c.toNat, by omega⟩
  let j : Fin 65 := ⟨e.toNat, by omega⟩
  let k : Fin 128 := ⟨n.toNat, by omega⟩
  have hCheck := bounded_check i j
  dsimp [i,j] at hCheck
  have hcCast : (c.toNat : ℤ)=c := Int.toNat_of_nonneg hc.le
  have hnCast : (n.toNat : ℤ)=n := Int.toNat_of_nonneg (by omega)
  have heCast : (e.toNat : ℤ)=e := Int.toNat_of_nonneg he.le
  have hWNat : c.toNat^3 < e.toNat^2 := by
    exact_mod_cast (show (c.toNat : ℤ)^3 < (e.toNat : ℤ)^2 by rwa [hcCast,heCast])
  have hWENat : e.toNat^2 < c.toNat^3+e.toNat := by
    exact_mod_cast (show (e.toNat : ℤ)^2 < (c.toNat : ℤ)^3+e.toNat by rwa [hcCast,heCast])
  have hOrderNat : c.toNat^2 ≤ 2*n.toNat := by
    exact_mod_cast (show (c.toNat : ℤ)^2 ≤ 2*(n.toNat : ℤ) by rwa [hcCast,hnCast])
  have hNENat : n.toNat < 2*e.toNat := by omega
  apply hCheck (by omega) (by omega) hWNat hWENat k (by dsimp [k]; omega) hOrderNat hNENat
  apply Int.ofNat_inj.mp
  push_cast
  rw [hcCast, hnCast, heCast]
  linear_combination hNorm

end A066023.SmallReflectedNorm

namespace A066023.LowerComplement

private theorem reflected_shift {n d D c : ℤ} (hn : 2 ≤ n) (hd : 0 < d)
    (hD : 0 < D) (hshift : D=n^3-d) (heq : n*d^2+1=c*D) :
    ∃ e : ℤ, 0 < c ∧ 0 < e ∧ e=c*n^2-d^2 ∧ n*e=c*d+1 ∧
      n^2*(c^3-e^2)=(c^2-2*n)*e+1 ∧ 2*n < c^2 ∧ e^2 < c^3 ∧
      n^3 < 2*c^3*d := by
  have hnPos : 0 < n := by omega
  have hc : 0 < c := by
    by_contra! hc
    have hneg := mul_nonpos_of_nonpos_of_nonneg hc hD.le
    have hpos : 0 < n*d^2+1 := by positivity
    omega
  rw [hshift] at heq
  let e := c*n^2-d^2
  have hquad : d^2 = c*n^2-e := by dsimp [e]; ring
  have hlinear : n*e=c*d+1 := by dsimp [e]; linear_combination -heq
  have he : 0 < e := by
    by_contra! he
    have hneg := mul_nonpos_of_nonneg_of_nonpos hnPos.le he
    have hpos := mul_pos hc hd
    omega
  have hsq : (n*e-1)^2=(c*d)^2 := by
    rw [show n*e-1=c*d by omega]
  have hnorm : n^2*(c^3-e^2)=(c^2-2*n)*e+1 := by
    linear_combination -hsq - c^2*hquad
  have horder : 2*n<c^2 := by
    by_contra! horder
    exact A066023.SmallReflectedNorm.exclude hn hc he horder hnorm
  have hright : 0 < (c^2-2*n)*e+1 := by
    have hprod := mul_pos (sub_pos.mpr horder) he
    omega
  have hgap : e^2 < c^3 := by
    by_contra! hgap
    have hneg := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg n) (sub_nonpos.mpr hgap)
    omega
  have hsmall : n^2 < c^2*e := by
    have hlower := mul_nonneg (sq_nonneg n) (show 0 ≤ c^3-e^2-1 by omega)
    have hnE : 1 ≤ n*e := by have := mul_pos hnPos he; omega
    nlinarith only [hnorm, hlower, hnE]
  have hheight : n^3 < 2*c^3*d := by
    have hmul := mul_lt_mul_of_pos_left hsmall hnPos
    have hlin := congrArg (fun z : ℤ => c^2*z) hlinear
    have hcdOne : 1 ≤ c*d := by have := mul_pos hc hd; omega
    have hprod := mul_le_mul_of_nonneg_left hcdOne (sq_nonneg c)
    nlinarith only [hmul, hlin, hprod]
  exact ⟨e, hc, he, rfl, hlinear, hnorm, horder, hgap, hheight⟩

private theorem near_bounds {n A L D m d c : ℤ} (hn : 2 ≤ n) (hA : n^2 < A)
    (hD : 0 < D) (hNear : n^3 < 2*D) (hm : 0 < m) (ht : m < n^3)
    (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hd : 0 < d) (hc : 0 < c) (hshift : D=n^3-d) (heq : n*d^2+1=c*D)
    (hheight : n^3 < 2*c^3*d) :
    A < 2*n^2 ∧ L ≤ A+1 ∧ n^9 < 54*d^7 ∧ n^2 < 54*(A-n^2+1)^7 := by
  have hnPos : 0 < n := by omega
  have hA₀ : 0 < A := by nlinarith only [hA, sq_nonneg n]
  have hAUpper : A < 2*n^2 := by
    have hMul := mul_lt_mul_of_pos_left hNear hA₀
    have hcancel : A*n^3 < (2*n^2)*n^3 := by nlinarith only [hMul, hleft, hm]
    exact lt_of_mul_lt_mul_right hcancel (by positivity)
  have hLUpper : L ≤ A+1 := by
    by_contra! hL
    have hProd := mul_le_mul_of_nonneg_right (show 2 ≤ L-A by omega) hD.le
    have htOne : m ≤ n^3-1 := by omega
    have hM := mul_le_mul_of_nonneg_right htOne (sq_nonneg n)
    nlinarith only [hProd, hM, hleft, hright, htOne, hNear, sq_nonneg n]
  have hcd : c*n^2 < 3*d^2 := by
    have hd2 : 1 ≤ d^2 := by have := sq_pos_of_pos hd; omega
    have hnd2 : 2 ≤ n*d^2 := by
      have := mul_le_mul_of_nonneg_left hd2 hnPos.le
      linarith only [this, hn]
    have hcNear := mul_lt_mul_of_pos_left hNear hc
    have hcancel : (c*n^2)*n < (3*d^2)*n := by
      nlinarith only [hnd2, hcNear, heq]
    exact lt_of_mul_lt_mul_right hcancel hnPos.le
  have hpow := pow_lt_pow_left₀ hcd (show 0 ≤ c*n^2 by positivity) (by decide : 3 ≠ 0)
  have hgap : n^9 < 54*d^7 := calc
    n^9 = n^3*n^6 := by ring
    _ < (2*c^3*d)*n^6 := mul_lt_mul_of_pos_right hheight (pow_pos hnPos _)
    _ = (c*n^2)^3*(2*d) := by ring
    _ < (3*d^2)^3*(2*d) := mul_lt_mul_of_pos_right hpow (by positivity)
    _ = 54*d^7 := by ring
  have hAD : A*d=(A-n^2)*n^3+m := by
    rw [hshift] at hleft
    linear_combination -hleft
  have hDUpper : d < (A-n^2+1)*n := by
    have hMul := mul_lt_mul_of_pos_right hA hd
    have hcancel : n^2*d < n^2*((A-n^2+1)*n) := by
      nlinarith only [hMul, hAD, ht]
    exact lt_of_mul_lt_mul_left hcancel (sq_nonneg n)
  have hseven := pow_lt_pow_left₀ hDUpper hd.le (by decide : 7 ≠ 0)
  have hcancel : n^2*n^7 < (54*(A-n^2+1)^7)*n^7 := by
    nlinarith only [hgap, hseven]
  exact ⟨hAUpper, hLUpper, hgap, lt_of_mul_lt_mul_right hcancel (by positivity)⟩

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

theorem dispatch {n A L D m : ℕ} (hn : 1 < n) (hA : n^2 < A) (hL : 0 < L)
    (hprim : A.Coprime L) (hnd : ¬ n∣m) (hleft : A*D+m=n^5) (hright : L*D=m*n^2+1)
    (hD : D < n^3) (hhom : (A*n^2+L)∣A^7+L^7) (hm : n < m) (ht : m < n^3)
    (hroot : (n^7+1)∣(m^7+1)) :
    Chart n A L D m ∧
      ((∃ d c e : ℤ, Near n A L D d c e) ∨
        (2*D ≤ n^3 ∧ 2*((n:ℤ)^2-1) < (A:ℤ))) := by
  have hDPos : 0 < D := by
    by_contra! hD
    have h0 : D=0 := by omega
    simp [h0] at hright
  refine ⟨⟨hn, hA, hL, hprim, hnd, hleft, hright, hDPos, hD, hhom, hm, ht, hroot⟩, ?_⟩
  have hnZ : (2:ℤ) ≤ n := by exact_mod_cast (show 2≤n by omega)
  have hnPos : 0 < (n:ℤ) := by omega
  have hAZ : (n:ℤ)^2 < (A:ℤ) := by exact_mod_cast hA
  have hmZ : 0 < (m:ℤ) := by exact_mod_cast (show 0 < m by omega)
  have htZ : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast ht
  have hDPosZ : 0 < (D:ℤ) := by exact_mod_cast hDPos
  have hDZ : (D:ℤ) < (n:ℤ)^3 := by exact_mod_cast hD
  have hlZ : (A:ℤ)*(D:ℤ)+m=(n:ℤ)^5 := by exact_mod_cast hleft
  have hrZ : (L:ℤ)*(D:ℤ)=m*(n:ℤ)^2+1 := by exact_mod_cast hright
  by_cases hnear : n^3 < 2*D
  · left
    have hnearZ : (n:ℤ)^3 < 2*(D:ℤ) := by exact_mod_cast hnear
    let d : ℤ := (n:ℤ)^3-(D:ℤ)
    let c : ℤ := (A:ℤ)*(n:ℤ)^2+(L:ℤ)-(n:ℤ)^4-(n:ℤ)*d
    have hd : 0 < d := sub_pos.mpr hDZ
    have hshift : (D:ℤ)=(n:ℤ)^3-d := by dsimp [d]; ring
    have hEq : (n:ℤ)*d^2+1=c*(D:ℤ) := by
      dsimp [d,c]
      linear_combination -((n:ℤ)^2*hlZ+hrZ)
    obtain ⟨e, hc, he, hquad, hcarry, hnorm, horder, hsign, hheight⟩ :=
      reflected_shift hnZ hd hDPosZ hshift hEq
    obtain ⟨hAU, hLU, hgap, hfirst⟩ :=
      near_bounds hnZ hAZ hDPosZ hnearZ hmZ htZ hlZ hrZ hd hc hshift hEq hheight
    exact ⟨d, c, e, hnear, by exact_mod_cast hAU, by exact_mod_cast hLU, hd, hc, he,
      hshift, hEq, hquad, hcarry, hnorm, horder, hsign, hgap, hfirst⟩
  · right
    have hFar := le_of_not_gt hnear
    refine ⟨hFar, ?_⟩
    have hFarZ : 2*(D:ℤ) ≤ (n:ℤ)^3 := by exact_mod_cast hFar
    by_contra! hsmall
    have hLow := mul_le_mul_of_nonneg_right hsmall hDPosZ.le
    have hweight : 0 ≤ (n:ℤ)^2-1 := by
      have := mul_nonneg (show 0 ≤ (n:ℤ)-2 by omega) hnPos.le
      nlinarith only [this, hnZ]
    have hHigh := mul_le_mul_of_nonneg_left hFarZ hweight
    nlinarith only [hLow, hHigh, hlZ, htZ]

end A066023.LowerComplement

namespace OMA.R_oeis_a066023_R4_H2_R1_H3_R1

open A066023.LowerComplement

/-- Below the cubic complement scale but above half of it, the reflected norm
gives a seventh-power gap and two strict carry restrictions. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ) (d c e : ℤ), Chart n A L D m → Near n A L D d c e → False

/-- At most half the cubic complement scale, the first carry is above the
doubled quadratic threshold. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ), Chart n A L D m → 2*D ≤ n^3 → 2*((n:ℤ)^2-1) < (A:ℤ) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1.H3 := by
  intro near far n A L D m hn hA hL hprim hnd hleft hright hD hhom hm ht hroot
  obtain ⟨chart, branches⟩ := dispatch hn hA hL hprim hnd hleft hright hD hhom hm ht hroot
  rcases branches with ⟨d,c,e,reflected⟩ | ⟨hFar,hFirst⟩
  · exact near n A L D m d c e chart reflected
  · exact far n A L D m chart hFar hFirst

end OMA.R_oeis_a066023_R4_H2_R1_H3_R1
