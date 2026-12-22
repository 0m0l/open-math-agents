import OMAReductions.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1
import Mathlib

namespace LittleMimir.A066023.FarQuotient

/-- The exact integer at the edge of the radial quadratic, including the
linear carry that determines it. -/
theorem radial_carry {n D q r h : ℤ} (hn : 0<n) (hD : 0<D) (hq : 0<q) (hr : 0≤r)
    (hdiv : n^3=q*D+r) (hhD : h*D=n*r^2+1) :
    ∃ e : ℤ, 0<h ∧ 0<e ∧ h*n^2=q*r^2+e ∧ n*e=h*r+q ∧
      IsCoprime n h ∧ IsCoprime r h ∧ IsCoprime r D := by
  have hh : 0<h := by
    by_contra! hb
    have hh0 := mul_nonpos_of_nonpos_of_nonneg hb hD.le
    have hn0 : 0≤n*r^2 := by positivity
    linarith only [hhD,hh0,hn0]
  let e := h*n^2-q*r^2
  have hc : n*e=h*r+q := by
    dsimp [e]
    linear_combination h*hdiv+q*hhD
  have he : 0<e := by
    by_contra! hb
    have hn0 := mul_nonpos_of_nonneg_of_nonpos hn.le hb
    have hhr : 0≤h*r := by positivity
    linarith only [hc,hn0,hhr,hq]
  refine ⟨e,hh,he,by dsimp [e]; ring,hc,?_,?_,?_⟩
  · exact ⟨-r^2,D,by linear_combination hhD⟩
  · exact ⟨-n*r,D,by linear_combination hhD⟩
  · exact ⟨-n*r,h,by linear_combination hhD⟩

theorem radial_gcd {n D q r h e : ℤ} (hhD : h*D=n*r^2+1) (hc : n*e=h*r+q) :
    h.gcd e=h.gcd q := by
  apply Nat.dvd_antisymm
  · have hd1 := Int.gcd_dvd_left h e
    have hd2 := Int.gcd_dvd_right h e
    have hdq : (h.gcd e:ℤ)∣q := by
      rw [show q=n*e-h*r by omega]
      exact dvd_sub (hd2.mul_left _) (hd1.mul_right _)
    exact_mod_cast (Int.dvd_gcd hd1 hdq)
  · have hd1 := Int.gcd_dvd_left h q
    have hd2 := Int.gcd_dvd_right h q
    have hdne : (h.gcd q:ℤ)∣n*e := by
      rw [hc]
      exact dvd_add (hd1.mul_right _) hd2
    have hde : (h.gcd q:ℤ)∣e := by
      have heq : e=h*D*e-(n*e)*r^2 := by linear_combination -e*hhD
      rw [heq]
      exact dvd_sub ((hd1.mul_right _).mul_right _) (hdne.mul_right _)
    exact_mod_cast (Int.dvd_gcd hd1 hde)

theorem quotient_square_lt_base {n q : ℤ} (hn : 0<n) (hq : 1≤q)
    (hSize : 40*q^6≤9*n^2) : q^2<n := by
  by_contra! hbad
  have h1 : n^2≤q^4 := by
    simpa only [show (4:ℕ)=2*2 by decide,pow_mul] using
      (pow_le_pow_left₀ hn.le hbad 2)
  have h2 : q^4≤q^6 := pow_le_pow_right₀ hq (by decide)
  have h3 : 0<q^6 := by positivity
  linarith only [h1,h2,h3,hSize]

/-- In the lower cofactor range, the radial remainder is the integer part
of the corresponding square root, and the slope is irrational. -/
theorem radial_floor {n q r h e : ℤ} (hn : 0<n) (hq : 0<q) (hr : 0≤r) (he : 0<e)
    (hquad : h*n^2=q*r^2+e) (hc : n*e=h*r+q) (hSize : q^2<n) (hh : h≤2*n) :
    (q*r)^2<q*h*n^2 ∧ q*h*n^2<(q*r+1)^2 ∧ ¬ IsSquare (q*h) := by
  have hLow : (q*r)^2<q*h*n^2 := by
    have hp : 0<q*e := by positivity
    nlinarith only [hp,show q*h*n^2=(q*r)^2+q*e by linear_combination q*hquad]
  have hHigh : q*h*n^2<(q*r+1)^2 := by
    have hEq : n*((q*r+1)^2-q*h*n^2)=q*(2*n-h)*r+n-q^2 := by
      linear_combination -q*n*hquad-q*hc
    have hNonneg : 0≤q*(2*n-h)*r := by
      exact mul_nonneg (mul_nonneg hq.le (by omega)) hr
    have hp : 0<n*((q*r+1)^2-q*h*n^2) := by linarith only [hEq,hNonneg,hSize]
    have hDiff := pos_of_mul_pos_right hp hn.le
    linarith only [hDiff]
  refine ⟨hLow,hHigh,?_⟩
  rintro ⟨a,ha⟩
  have hsq : q*h*n^2=(|a| * n)^2 := by rw [ha, mul_pow, sq_abs]; ring
  rw [hsq] at hLow hHigh
  have hqr : 0≤q*r := by positivity
  have han : 0 ≤ |a| * n := by positivity
  have h1 : q*r < |a| * n := lt_of_pow_lt_pow_left₀ 2 han hLow
  have h2 : |a| * n < q*r+1 := lt_of_pow_lt_pow_left₀ 2 (by omega) hHigh
  omega

/-- The upper cofactor range in the small-quotient chart forces a
cubic power gap for the Euclidean remainder. -/
theorem large_cofactor_cube_gap {n D q r h : ℤ} (hn : 0<n) (hD : 1<D)
    (hq : 2≤q) (hr : 2≤r) (hdiv : n^3=q*D+r)
    (hhD : h*D=n*r^2+1) (hSize : 40*q^6≤9*n^2) (hh : 2*n<h) :
    2*D<r^2 ∧ 2*n^4<r^3 := by
  have hStep : n*2*D+D≤h*D := by
    have h := mul_le_mul_of_nonneg_right (show 2*n+1≤h by omega) (show 0≤D by omega)
    nlinarith only [h]
  have hGap : 2*D<r^2 := by
    by_contra! hb
    have hc := mul_le_mul_of_nonneg_left hb hn.le
    nlinarith only [hc,hStep,hhD,hD]
  have hRad : 2*n^3<(q+1)*r^2 := by
    have hqr := mul_lt_mul_of_pos_left hGap (show 0<q by omega)
    have hrB := mul_nonneg (show 0≤r-2 by omega) (show 0≤r by omega)
    nlinarith only [hqr,hrB,hdiv]
  have hnQ : 2*q^3<n := by
    by_contra! hb
    have hp := pow_le_pow_left₀ hn.le hb 2
    have hP : 0<q^6 := by positivity
    nlinarith only [hp,hSize,hP]
  have hQ : (q+1)^3<2*n := by
    have hp := pow_le_pow_left₀ (show 0≤2*(q+1) by omega)
      (show 2*(q+1)≤3*q by omega) 3
    nlinarith only [hp,hnQ,hn]
  have hPow := pow_lt_pow_left₀ hRad (by positivity : 0≤2*n^3) (by decide : (3:ℕ)≠0)
  have hUpper := mul_lt_mul_of_pos_right hQ (show 0<r^6 by positivity)
  have hI : 2*n*(4*n^8)<2*n*r^6 := by
    calc
      2*n*(4*n^8) = (2*n^3)^3 := by ring
      _ < ((q+1)*r^2)^3 := hPow
      _ = (q+1)^3*r^6 := by ring
      _ < 2*n*r^6 := hUpper
  have hSq := lt_of_mul_lt_mul_left hI (by positivity : 0≤2*n)
  have hCube : (2*n^4)^2<(r^3)^2 := by
    calc
      (2*n^4)^2 = 4*n^8 := by ring
      _ < r^6 := hSq
      _ = (r^3)^2 := by ring
  exact ⟨hGap,lt_of_pow_lt_pow_left₀ 2 (by positivity) hCube⟩

end LittleMimir.A066023.FarQuotient

namespace OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1_H3_R1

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

private def quotient (n D : ℕ) : ℤ := (n^3/D : ℕ)
private def remainder (n D : ℕ) : ℤ := (n^3%D : ℕ)

private structure SmallQuotient (n A D : ℕ) : Prop where
  far : 2*D ≤ n^3
  first : 2*((n:ℤ)^2-1)<(A:ℤ)
  quotientCutoff : 20*(n^3/D) ≤ n
  quotientPower : 40*(n^3/D)^6 ≤ 9*n^2
  elliptic : Elliptic n D
  remainderFloor : n < n^3%D
  firstImproved : (n^3/D)*n^2 < A
  priorGap : 20*(n^3/D)^12≤n → 2*n^5<5*(n^3%D)^4

private structure Radial (n D : ℕ) (h e : ℤ) : Prop where
  hPositive : 0<h
  ePositive : 0<e
  hD : h*D=(n:ℤ)*(remainder n D)^2+1
  quadratic : h*(n:ℤ)^2=quotient n D*(remainder n D)^2+e
  linear : (n:ℤ)*e=h*remainder n D+quotient n D
  baseCoprime : IsCoprime (n:ℤ) h
  radialCoprime : IsCoprime (remainder n D) h
  divisorCoprime : IsCoprime (remainder n D) (D:ℤ)
  exactContent : h.gcd e=h.gcd (quotient n D)

/-- A small first radial cofactor fixes the integer square-root bracket
for the Euclidean remainder and makes the slope irrational. -/
def H1 : Prop :=
  ∀ (n A L D m : ℕ) (h e : ℤ), Chart n A L D m → SmallQuotient n A D → Radial n D h e →
    h≤2*(n:ℤ) → (quotient n D*remainder n D)^2<quotient n D*h*(n:ℤ)^2 →
    quotient n D*h*(n:ℤ)^2<(quotient n D*remainder n D+1)^2 →
    ¬ IsSquare (quotient n D*h) → False

/-- A larger radial cofactor gives a new separation with exponent four thirds. -/
def H2 : Prop :=
  ∀ (n A L D m : ℕ) (h e : ℤ), Chart n A L D m → SmallQuotient n A D → Radial n D h e →
    2*(n:ℤ)<h → 2*(D:ℤ)<(remainder n D)^2 →
    2*(n:ℤ)^4<(remainder n D)^3 → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1.H3 := by
  intro low high
  unfold OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1.H3
  intro n A L D m chart hFar hFirst h20 hSize ell hR hA hStrong
  rcases chart with ⟨hn0,hAL,hL,hPrim,hnd,hLeft,hRight,hDP,hDU,hHom,hML,hMH,hOriginal⟩
  have chart : Chart n A L D m :=
    ⟨hn0,hAL,hL,hPrim,hnd,hLeft,hRight,hDP,hDU,hHom,hML,hMH,hOriginal⟩
  change Elliptic n D at ell
  have hSmall : SmallQuotient n A D := ⟨hFar,hFirst,h20,hSize,ell,hR,hA,hStrong⟩
  let q := quotient n D
  let r := remainder n D
  have hn : 0<(n:ℤ) := by exact_mod_cast (show 0<n by have := chart.base; omega)
  have hDN := chart.complementPositive
  have hD : 0<(D:ℤ) := by exact_mod_cast hDN
  have hD1 : 1<(D:ℤ) := by
    have hrd := Nat.mod_lt (n^3) hDN
    exact_mod_cast (show 1<D by have := chart.base; omega)
  have hq : 2≤q := by
    dsimp [q,quotient]
    exact_mod_cast (Nat.le_div_iff_mul_le hDN).2 hFar
  have hr : 2≤r := by
    dsimp [r,remainder]
    exact_mod_cast (show 2≤n^3%D by have := chart.base; omega)
  have hEuclid : (n:ℤ)^3=q*D+r := by
    dsimp [q,r,quotient,remainder]
    have heq : n^3=(n^3/D)*D+n^3%D := by
      simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div (n^3) D).symm
    exact_mod_cast heq
  have hSizeZ : 40*q^6≤9*(n:ℤ)^2 := by
    dsimp [q,quotient]
    exact_mod_cast hSize
  obtain ⟨h,_,_,_,_,_,hhD,_,_,_,_⟩ := ell
  change h*(D:ℤ)=(n:ℤ)*r^2+1 at hhD
  obtain ⟨e,hh,he,hquad,hc,hnc,hrc,hDc⟩ := LittleMimir.A066023.FarQuotient.radial_carry
    hn hD (show 0<q by omega) (show 0≤r by omega) hEuclid hhD
  have hCoprime := LittleMimir.A066023.FarQuotient.radial_gcd hhD hc
  have hData : Radial n D h e := ⟨hh,he,hhD,hquad,hc,hnc,hrc,hDc,hCoprime⟩
  by_cases hCut : h≤2*(n:ℤ)
  · have hQ2 := LittleMimir.A066023.FarQuotient.quotient_square_lt_base hn (by omega : 1≤q) hSizeZ
    obtain ⟨hL,hU,hN⟩ := LittleMimir.A066023.FarQuotient.radial_floor
      hn (by omega : 0<q) (by omega : 0≤r) he hquad hc hQ2 hCut
    exact low n A L D m h e chart hSmall hData hCut hL hU hN
  · obtain ⟨hD2,hR3⟩ := LittleMimir.A066023.FarQuotient.large_cofactor_cube_gap
      hn hD1 hq hr hEuclid hhD hSizeZ (lt_of_not_ge hCut)
    exact high n A L D m h e chart hSmall hData (lt_of_not_ge hCut) hD2 hR3

end OMA.R_oeis_a066023_R4_H2_R1_H3_R1_H2_R1_H3_R1
