import OMAReductions.R_oeis_a066023_R3_H2_R3_H2_R1
import Mathlib

namespace OMA.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1

private def phi (n : ℤ) := n^6-n^5+n^4-n^3+n^2-n+1

private def lowerNorm (b : ℤ) := b^6+b^5+15*b^4-13*b^3+b^2+b+1

private def shiftedNorm (b : ℤ) := 1597*b^6+4446*b^5+5412*b^4+3480*b^3+1520*b^2+288*b+64

private theorem half_norm_dvd {n S b : ℤ} (hSq : 2*S=n^2+b*n+1-b) (hF : S∣phi n) :
    S ∣ lowerNorm b := by
  let D := n^2+b*n+1-b
  let c := b^5+3*b^4-3*b^3-3*b^2+3*b
  let d := -b^5-5*b^4-3*b^3+5*b^2-b-1
  let q := n^4-n^3*b-n^3+n^2*b^2+2*n^2*b-n*b^3-3*n*b^2+b^4+4*b^3+b^2-2*b+1
  have hD : S∣D := ⟨2,by dsimp [D]; linear_combination -hSq⟩
  have hR : S∣c+n*d := by
    rw [show c+n*d=phi n-D*q by unfold c d phi D q; ring]
    exact dvd_sub hF (hD.mul_right _)
  rw [show lowerNorm b=(c+n*d)*(c-(n+b)*d)+D*d^2 by unfold lowerNorm c d D; ring]
  exact dvd_add (hR.mul_right _) (hD.mul_right _)

private theorem norm_pos {b : ℤ} (hb : 0≤b) : 0<lowerNorm b := by
  by_cases he : b=0
  · norm_num [he,lowerNorm]
  · have hx : 0≤b^3*(15*b-13) := mul_nonneg (by positivity) (by omega)
    unfold lowerNorm
    nlinarith only [hx,hb,show 0≤b^6 by positivity,show 0≤b^5 by positivity,sq_nonneg b]

private theorem square_geometry {n A S : ℤ} (hn : 3≤n) (hMass : n^2<2*S)
    (hSq : S+(n-1)*A=n^2) :
    let b := n+1-2*A
    0≤b ∧ 2*S=n^2+b*n+1-b := by
  intro b
  have hEq : 2*S=n^2+b*n+1-b := by dsimp [b]; linear_combination 2*hSq
  refine ⟨?_,hEq⟩
  by_contra! hNeg
  have hScale := mul_le_mul_of_nonneg_left (show b≤-1 by omega) (show 0≤n-1 by omega)
  nlinarith only [hScale,hEq,hMass,hn]

private theorem half_norm_upper {b : ℤ} (hb : 2≤b) : lowerNorm b≤4*b^6 := by
  let x := b-2
  have hx : 0≤x := by dsimp [x]; omega
  have he : 4*b^6-lowerNorm b=3*x^6+35*x^5+155*x^4+333*x^3+357*x^2+167*x+17 := by
    unfold x lowerNorm
    ring
  have hp : 0≤3*x^6+35*x^5+155*x^4+333*x^3+357*x^2+167*x+17 := by positivity
  omega

private theorem companion_mass_equation {n M A S G : ℤ} (hn : n≠0)
    (hFG : G*S=phi n) (hGA : G*A=n^2*M+1) (hSq : S+(n-1)*A=n^2) :
    S*M=A*(n^4-n^3+n^2-n+1)-1 := by
  have hSMn : n^2*(S*M)=A*phi n-S := by linear_combination -S*hGA+A*hFG
  apply mul_left_cancel₀ (a := n^2) (pow_ne_zero _ hn)
  unfold phi at *
  linear_combination hSMn-hSq

/-- The original shifted condition supplies a second norm in the same offset. -/
private theorem shifted_norm_dvd {n M A S G : ℤ} (hn : n≠0) (hFG : G*S=phi n) (hGA : G*A=n^2*M+1)
    (hSq : S+(n-1)*A=n^2) (hRoot : n+1∣M^7+1) :
    let b := n+1-2*A
    n+1∣49*b*shiftedNorm b := by
  intro b
  let H := n^4-n^3+n^2-n+1
  have hSM : S*M=A*H-1 := companion_mass_equation hn hFG hGA hSq
  have hEq : 2*S=n^2+b*n+1-b := by dsimp [b]; linear_combination 2*hSq
  have hLift : (n+1)∣(2-2*b)*M-(-5*b-2) := by
    refine ⟨H-b*(n^3-2*n^2+3*n-4)-(n-1+b)*M,?_⟩
    dsimp [b,H] at *
    linear_combination 2*hSM-M*hEq
  have hM : -5*b-2 ≡ (2-2*b)*M [ZMOD n+1] := Int.modEq_iff_dvd.mpr hLift
  have hD : (n+1)∣((2-2*b)*M)^7+(2-2*b)^7 := by
    rw [show ((2-2*b)*M)^7+(2-2*b)^7=(2-2*b)^7*(M^7+1) by ring]
    exact hRoot.mul_left _
  have hDiff := Int.modEq_iff_dvd.mp (hM.pow 7)
  have hSum := dvd_sub hD hDiff
  rw [show (((2-2*b)*M)^7+(2-2*b)^7)-(((2-2*b)*M)^7-(-5*b-2)^7)=
        -(49*b*shiftedNorm b) by unfold shiftedNorm; ring] at hSum
  exact dvd_neg.mp hSum

set_option maxHeartbeats 3000000 in
private theorem small_half_table : ∀ (x : Fin 61) (y : Fin 4), 3≤x.val →
    let n := (x.val:ℤ)
    let b := (y.val:ℤ)
    let S := (n^2+b*n+1-b)/2
    let A := (n+1-b)/2
    let M := (A*(n^4-n^3+n^2-n+1)-1)/S
    S∣lowerNorm b → ¬n^7+1∣M^7+1 := by decide +kernel

/-- Exact cyclotomic mass near half a square forces a growing deficit. -/
private theorem half_mass_frontier {n M A S G : ℤ} (hn : 3≤n) (hMass : n^2<2*S)
    (hSq : S+(n-1)*A=n^2) (hFG : G*S=phi n) (hGA : G*A=n^2*M+1)
    (hRoot : n^7+1∣M^7+1) :
    let b := n+1-2*A
    4≤b ∧ S∣lowerNorm b ∧ n^2<8*b^6 := by
  intro b
  obtain ⟨hb0,hShape⟩ := square_geometry hn hMass hSq
  change 0≤b at hb0
  change 2*S=n^2+b*n+1-b at hShape
  have hSD : S∣phi n := ⟨G,by simpa only [mul_comm] using hFG.symm⟩
  have hNorm := half_norm_dvd hShape hSD
  have hLe := Int.le_of_dvd (norm_pos hb0) hNorm
  have hLo : 4≤b := by
    by_contra! hb
    have hConst : lowerNorm b≤1849 := by interval_cases b <;> norm_num [lowerNorm]
    have hN : n<61 := by
      by_contra! h
      have hP := pow_le_pow_left₀ (show (0:ℤ)≤61 by decide) h 2
      norm_num at hP
      omega
    let x : Fin 61 := ⟨n.toNat,by omega⟩
    let y : Fin 4 := ⟨b.toNat,by omega⟩
    have hx : (x.val:ℤ)=n := by dsimp [x]; omega
    have hy : (y.val:ℤ)=b := by dsimp [y]; omega
    have hX : 3≤x.val := by omega
    have hSf : (n^2+b*n+1-b)/2=S := by rw [←hShape,Int.mul_ediv_cancel_left _ (by decide)]
    have hAf : (n+1-b)/2=A := by
      rw [show n+1-b=2*A by dsimp [b]; ring,Int.mul_ediv_cancel_left _ (by decide)]
    have hS0 : S≠0 := by nlinarith only [hMass,sq_nonneg n]
    have hMf : (A*(n^4-n^3+n^2-n+1)-1)/S=M := by
      rw [←companion_mass_equation (show n≠0 by omega) hFG hGA hSq,Int.mul_ediv_cancel_left _ hS0]
    have hBad := small_half_table x y hX
    dsimp only at hBad
    rw [hx,hy,hSf,hAf,hMf] at hBad
    exact hBad hNorm hRoot
  have ht := half_norm_upper (show 2≤b by omega)
  exact ⟨hLo,hNorm,by nlinarith only [hMass,hLe,ht]⟩

private def integralNorm (k : ℤ) : ℤ :=
  let l := 7-k
  let c := (l-k)*(l^2+k^2)
  let b := l^2-l*k+k^2
  c^2+k*l*b^2

private theorem integral_norm_dvd {n S k : ℤ} (hSq : 7*S=(7-k)*n^2+k) (hF : S∣phi n) :
    S∣integralNorm k := by
  let l := 7-k
  let x := l*n^2
  let c := (l-k)*(l^2+k^2)
  let b := l^2-l*k+k^2
  let q := x^2-x*k+k^2+l*(x-k)+l^2-n*(l*(x-k)+l^2)
  have hD : S∣x+k := ⟨7,by dsimp [x,l]; linear_combination -hSq⟩
  have hr : S∣c-n*l*b := by
    rw [show c-n*l*b=l^3*phi n-(x+k)*q by unfold l x c b q phi; ring]
    exact dvd_sub (hF.mul_left _) (hD.mul_right _)
  rw [show integralNorm k=(c-n*l*b)*(c+n*l*b)+(x+k)*l*b^2 by
    unfold integralNorm l x c b; dsimp; ring]
  exact dvd_add (hr.mul_right _) ((hD.mul_right l).mul_right _)

set_option maxHeartbeats 3000000 in
private theorem integral_small_table : ∀ (x : Fin 283) (y : Fin 4), 3≤x.val → 1≤y.val →
    let n := (x.val:ℤ)
    let k := (y.val:ℤ)
    let S := ((7-k)*n^2+k)/7
    let A := (k*(n+1))/7
    let M := (A*(n^4-n^3+n^2-n+1)-1)/S
    (7:ℤ)∣k*(n+1) → (7:ℤ)∣(7-k)*n^2+k → S∣integralNorm k → ¬n+1∣M+1 := by decide +kernel

/-- An integral shifted ratio is impossible in the low-mass chart, for any support. -/
private theorem no_integral_shift_of_half_mass {n M A S G : ℤ} (hn : 3≤n) (hA : 0<A)
    (hMass : n^2<2*S) (hSq : S+(n-1)*A=n^2) (hFG : G*S=phi n) (hGA : G*A=n^2*M+1) :
    ¬n+1∣M+1 := by
  intro hShift
  have hSM := companion_mass_equation (show n≠0 by omega) hFG hGA hSq
  have hFormula : S*(M+1)=7*A+(n+1)*(A*(n^3-2*n^2+3*n-5)+n-1) := by
    linear_combination hSM+hSq
  have hSeven : n+1∣7*A := by
    have hd := dvd_sub (hShift.mul_left S) (dvd_mul_right (n+1) (A*(n^3-2*n^2+3*n-5)+n-1))
    rwa [hFormula,add_sub_cancel_right] at hd
  obtain ⟨k,hK⟩ := hSeven
  have hK0 : 0<k := by
    have hh : 0<(n+1)*k := by rw [←hK]; positivity
    exact pos_of_mul_pos_right hh (by omega)
  have hKcap : k≤3 := by
    by_contra! hh
    have hScale := mul_le_mul_of_nonneg_left (show 4≤k by omega) (show 0≤n+1 by omega)
    have hOffset := (square_geometry hn hMass hSq).1
    change 0≤n+1-2*A at hOffset
    nlinarith only [hScale,hOffset,hK,hn]
  have h7S : 7*S=(7-k)*n^2+k := by linear_combination 7*hSq-(n-1)*hK
  have hSD : S∣phi n := ⟨G,by simpa only [mul_comm] using hFG.symm⟩
  have hNorm := integral_norm_dvd h7S hSD
  have hPos : 0 < integralNorm k := by interval_cases k <;> norm_num [integralNorm]
  have hCap : integralNorm k≤39991 := by interval_cases k <;> norm_num [integralNorm]
  have hLe := (Int.le_of_dvd hPos hNorm).trans hCap
  have hnCap : n<283 := by
    by_contra! h
    have hPow := pow_le_pow_left₀ (show (0:ℤ)≤283 by decide) h 2
    norm_num at hPow
    omega
  let x : Fin 283 := ⟨n.toNat,by omega⟩
  let y : Fin 4 := ⟨k.toNat,by omega⟩
  have hx : (x.val:ℤ)=n := by dsimp [x]; omega
  have hy : (y.val:ℤ)=k := by dsimp [y]; omega
  have hX : 3≤x.val := by omega
  have hY : 1≤y.val := by omega
  have hSf : ((7-k)*n^2+k)/7=S := by rw [←h7S,Int.mul_ediv_cancel_left _ (by decide)]
  have hAf : (k*(n+1))/7=A := by rw [mul_comm k,←hK,Int.mul_ediv_cancel_left _ (by decide)]
  have hS0 : S≠0 := by nlinarith only [hMass,sq_nonneg n]
  have hMf : (A*(n^4-n^3+n^2-n+1)-1)/S=M := by
    rw [←hSM,Int.mul_ediv_cancel_left _ hS0]
  have hAd : (7:ℤ)∣k*(n+1) := ⟨A,by linear_combination -hK⟩
  have hSd : (7:ℤ)∣(7-k)*n^2+k := ⟨S,h7S.symm⟩
  have hBad := integral_small_table x y hX hY
  dsimp only at hBad
  rw [hx,hy,hSf,hAf,hMf] at hBad
  exact hBad hAd hSd hNorm hShift

open OMA.R_oeis_a066023_R3_H2_R3

/-- The full low-mass complement has two norm divisors and a fractional shift. -/
private def Refined (range : ℤ → Prop) : Prop :=
  ∀ n p r s : ℕ, 3≤n → p.Prime → r≠s →
    let N := n^7+1
    let Q := p^(N.factorization p)
    let M := n^5%Q
    let F := N/(n+1)
    let G := F.gcd (n^5-M)
    let S := F/G
    let A : ℕ := (n^2*M+1)/G
    Q∣F → n^3<Q → Q<2*n^4 → n<M → M<n^3 →
    r.Prime → r≠p → 7∣r-1 → r∣F → ¬r∣n+1 → r∣M^7+1 → ¬r∣n^5-M →
    s.Prime → s≠p → 7∣s-1 → s∣F → ¬s∣n+1 → s∣M^7+1 → ¬s∣n^5-M → n≤S →
    G*S=F → G*A=n^2*M+1 → 0<A → (n-1)*A<S → S<n^3 →
    S.Coprime (n^5-M) → S.Coprime G → S.Coprime A →
    r^F.factorization r * s^F.factorization s ∣ S →
    (∀ h : ℕ, 0<h → h*M<n^3 → h*n^2<(h+1)*S) →
    S<n^2 → S+(n-1)*A=n^2 →
    let b := (n:ℤ)+1-2*(A:ℤ)
    4≤b → (S:ℤ)∣lowerNorm b → (n:ℤ)^2<8*b^6 →
    ((n:ℤ)+1)∣49*b*shiftedNorm b → (¬n+1∣M+1) → range b → ¬N/Q∣M^7+1

def H1 : Prop := Refined fun b => b≤7

def H2 : Prop := Refined fun b => 8≤b

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R3_H2_R1.H1 := by
  intro small large n p r s hn hp hrs N Q M F G S A hQF hQlo hQhi hMlo hMhi
    hr hrP hrOrd hrF hrShift hrRoot hrD hs hsP hsOrd hsF hsShift hsRoot hsD
    hSlo hGS hGA hA hCarry hCap hSD hSG hSA hBlocks hMass ell hSq _ hBounds hRest
  obtain ⟨hBelow,hEll⟩ := hBounds
  have hSquare : S+(n-1)*A=n^2 := by simpa [hEll] using hSq
  have hRoot : N∣M^7+1 := (complementary_test n p hp).2 hRest
  have hnz : 3≤(n:ℤ) := by exact_mod_cast hn
  have hApos : 0<(A:ℤ) := by exact_mod_cast hA
  have hMassN : n^2<2*S := by simpa using hMass 1 (by decide) (by simpa using hMhi)
  have hMassZ : (n:ℤ)^2<2*(S:ℤ) := by exact_mod_cast hMassN
  have hGSZ : (G:ℤ)*(S:ℤ)=phi n := by
    unfold phi
    rw [←cyclo_cast n]
    exact_mod_cast hGS
  have hGAZ : (G:ℤ)*(A:ℤ)=(n:ℤ)^2*(M:ℤ)+1 := by exact_mod_cast hGA
  have hSquareZ : (S:ℤ)+((n:ℤ)-1)*(A:ℤ)=(n:ℤ)^2 := by
    have hz := congrArg (fun z : ℕ => (z:ℤ)) hSquare
    push_cast [Nat.cast_sub (show 1≤n by omega)] at hz
    exact hz
  have hRootZ : (n:ℤ)^7+1∣(M:ℤ)^7+1 := by exact_mod_cast hRoot
  have hShiftZ : (n:ℤ)+1∣(M:ℤ)^7+1 := by exact_mod_cast (shifted_dvd n).trans hRoot
  obtain ⟨hB,hNorm,hHeight⟩ := half_mass_frontier hnz hMassZ hSquareZ hGSZ hGAZ hRootZ
  have hNormShift := shifted_norm_dvd (show (n:ℤ)≠0 by omega) hGSZ hGAZ hSquareZ hShiftZ
  have hFrac : ¬n+1∣M+1 := by
    exact_mod_cast no_integral_shift_of_half_mass hnz hApos hMassZ hSquareZ hGSZ hGAZ
  let b := (n:ℤ)+1-2*(A:ℤ)
  by_cases hCut : b≤7
  · exact small n p r s hn hp hrs hQF hQlo hQhi hMlo hMhi
      hr hrP hrOrd hrF hrShift hrRoot hrD hs hsP hsOrd hsF hsShift hsRoot hsD
      hSlo hGS hGA hA hCarry hCap hSD hSG hSA hBlocks hMass hBelow hSquare
      hB hNorm hHeight hNormShift hFrac hCut hRest
  · exact large n p r s hn hp hrs hQF hQlo hQhi hMlo hMhi
      hr hrP hrOrd hrF hrShift hrRoot hrD hs hsP hsOrd hsF hsShift hsRoot hsD
      hSlo hGS hGA hA hCarry hCap hSD hSG hSA hBlocks hMass hBelow hSquare
      hB hNorm hHeight hNormShift hFrac (show 8≤b by omega) hRest

end OMA.R_oeis_a066023_R3_H2_R3_H2_R1_H1_R1
