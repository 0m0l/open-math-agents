import OMAReductions.R_oeis_a066023_R3_H2_R1_H2_R1
import Mathlib

namespace A066023.PrimitiveSecondCarry

private def cubic (L s k : ℤ) : ℤ :=
  k*L^3-(6*s^2+2)*L^2-(4*s^3+9*s+2*k)*L-s^4-(4*s+k)^2

private def poly (a b d x : ℤ) : ℤ := x^3-a*x^2-b*x-d

private def center (s k : ℤ) : ℤ := 648*s^2+72*k*s+216-5*k^2

private def scaled (s k x : ℤ) : ℤ :=
  poly (108*(6*s^2+2)) (11664*k*(4*s^3+9*s+2*k))
    (1259712*k^2*(s^4+(4*s+k)^2)) x

private theorem sign_at {a b d x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hRoot : poly a b d x = 0) :
    (poly a b d y < 0 → y < x) ∧ (0 < poly a b d y → x < y) := by
  have hEq : x^2*poly a b d y =
      (y-x)*(x^2*y^2+b*x*y+d*(x+y)) := by
    unfold poly at *
    linear_combination y^2*hRoot
  have hF : 0 < x^2*y^2+b*x*y+d*(x+y) := by positivity
  have hx2 : 0 < x^2 := by positivity
  constructor
  · intro hNeg
    by_contra! h
    have hProd := mul_nonneg (sub_nonneg.mpr h) hF.le
    have hNeg' := mul_neg_of_pos_of_neg hx2 hNeg
    linarith only [hEq,hProd,hNeg']
  · intro hPos
    by_contra! h
    have hProd := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hF.le
    have hPos' := mul_pos hx2 hPos
    linarith only [hEq,hProd,hPos']

private theorem center_signs {s k : ℤ} (hk : 1 ≤ k) (hs : 144*k^3 ≤ s) :
    0 < center s k ∧ scaled s k (center s k) < 0 ∧ 0 < scaled s k (center s k+1) := by
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℤ, 0 ≤ t ∧ s = 144*k^3+t := ⟨s-144*k^3,by omega,by ring⟩
  obtain ⟨v,hv,rfl⟩ : ∃ v : ℤ, 0 ≤ v ∧ k = 1+v := ⟨k-1,by omega,by ring⟩
  simp only [center,scaled,poly]
  refine ⟨?_,?_,?_⟩
  · ring_nf
    positivity
  · rw [← neg_pos]
    ring_nf
    positivity
  · ring_nf
    positivity

/-- The scaled positive root is trapped between consecutive integers
when the deficit is at least a fixed multiple of the second carry cubed. -/
theorem deficit_lt_carry_cube {L s k : ℤ} (hL : 0 < L) (hs : 0 < s) (hk : 0 < k)
    (hRoot : cubic L s k = 0) : s < 144*k^3 := by
  by_contra! hLarge
  obtain ⟨hc,hcLo,hcHi⟩ := center_signs (by omega : 1 ≤ k) hLarge
  let X := 108*k*L
  have hX : 0 < X := by dsimp only [X]; positivity
  have hScaled : scaled s k X = 0 := by
    dsimp only [X,scaled,poly]
    unfold cubic at hRoot
    linear_combination (1259712*k^2)*hRoot
  have hb : 0 ≤ 11664*k*(4*s^3+9*s+2*k) := by positivity
  have hd : 0 ≤ 1259712*k^2*(s^4+(4*s+k)^2) := by positivity
  have hL := (sign_at hX hc hb hd hScaled).1 hcLo
  have hR := (sign_at hX (show 0 < center s k+1 by omega) hb hd hScaled).2 hcHi
  omega

private def localCenter (s : ℤ) : ℤ := center s 1 / 108

private theorem finite_one_bracket : ∀ i : Fin 144, 0 < i.val →
    let s : ℤ := i.val
    let b := localCenter s
    0 < b ∧ cubic b s 1 < 0 ∧ cubic (b+1) s 1 ≠ 0 ∧ 0 < cubic (b+2) s 1 := by
  decide +kernel

/-- The uniform bound makes the entire first second-carry line finite. -/
theorem carry_ne_one {L s k : ℤ} (hL : 0 < L) (hs : 0 < s) (hk : 0 < k)
    (hRoot : cubic L s k = 0) : k ≠ 1 := by
  rintro rfl
  have hS := deficit_lt_carry_cube hL hs hk hRoot
  norm_num at hS
  let i : Fin 144 := ⟨s.toNat, by omega⟩
  have hi : 0 < i.val := by
    change 0 < s.toNat
    omega
  obtain ⟨hb,hlo,hmid,hhi⟩ := finite_one_bracket i hi
  have hI : (i.val:ℤ) = s := Int.toNat_of_nonneg hs.le
  rw [hI] at hb hlo hmid hhi
  have hPoly : poly (6*s^2+2) (4*s^3+9*s+2) (s^4+(4*s+1)^2) L = 0 := by
    unfold cubic at hRoot
    unfold poly
    simpa only [one_mul,mul_one,sub_add_eq_sub_sub] using hRoot
  have hPolyLo : poly (6*s^2+2) (4*s^3+9*s+2) (s^4+(4*s+1)^2) (localCenter s) < 0 := by
    unfold cubic at hlo
    unfold poly
    simpa only [one_mul,mul_one,sub_add_eq_sub_sub] using hlo
  have hPolyHi : 0 < poly (6*s^2+2) (4*s^3+9*s+2) (s^4+(4*s+1)^2) (localCenter s+2) := by
    unfold cubic at hhi
    unfold poly
    simpa only [one_mul,mul_one,sub_add_eq_sub_sub] using hhi
  have hF : 0 ≤ 4*s^3+9*s+2 := by positivity
  have hD : 0 ≤ s^4+(4*s+1)^2 := by positivity
  have hB1 := (sign_at hL hb hF hD hPoly).1 hPolyLo
  have hB2 := (sign_at hL (show 0 < localCenter s+2 by omega) hF hD hPoly).2 hPolyHi
  have hEq : L = localCenter s+1 := by omega
  exact hmid (hEq ▸ hRoot)

private theorem carry_times_L {L s k : ℤ} (hs : 0 < s) (hk : 0 < k) (hr : 3*s < L)
    (hK : k ≤ L-2*s) (hRoot : cubic L s k = 0) : k*L < 20*s^2 := by
  have hL : 0 < L := by omega
  have hL2 : 0 < L^2 := by positivity
  have hb1 := mul_lt_mul_of_pos_left (show 2*s < L by omega) (show 0 < 2*s^2*L by positivity)
  have hb2 := mul_lt_mul_of_pos_right hr (show 0 < 3*L by positivity)
  have hb3 := mul_lt_mul_of_pos_right (show k < L by omega) (show 0 < 2*L by positivity)
  have hsL := pow_lt_pow_left₀ (show s < L by omega) hs.le (by decide : 2 ≠ 0)
  have hb4 := mul_lt_mul_of_pos_left hsL (pow_pos hs 2)
  have hb5 := pow_lt_pow_left₀ (show 4*s+k < 2*L by omega)
    (show 0 ≤ 4*s+k by omega) (by decide : 2 ≠ 0)
  have hs1 := pow_le_pow_left₀ (show (0:ℤ) ≤ 1 by decide) (show 1 ≤ s by omega) 2
  have hc := mul_le_mul_of_nonneg_right hs1 hL2.le
  have hP : (k*L)*L^2 < (20*s^2)*L^2 := by
    unfold cubic at hRoot
    nlinarith only [hRoot,hb1,hb2,hb3,hb4,hb5,hc]
  exact lt_of_mul_lt_mul_right hP hL2.le

/-- The unit-cofactor chart has an exact second carry and a quintic
bound on the cube of the first carry in terms of its deficit. -/
theorem unit_second_carry {n A L : ℤ} (hn : 0 < n) (hL : 0 < L) (hLA : L < A) (hAn : A < n)
    (hSize : A^2 ≤ 2*n) (hNorm : n*(L^3-A*n) = A^3+L) :
    let s := A-L
    let k := L^3-A*n-L-4*s
    2 ≤ k ∧ 3*s < L ∧ k ≤ L-2*s ∧
      k*L^3 = (6*s^2+2)*L^2+(4*s^3+9*s+2*k)*L+s^4+(4*s+k)^2 ∧
      s < 144*k^3 ∧ k*L < 20*s^2 ∧ L^3 < 1152000*s^5 ∧ A^3 < 3000000*s^5 := by
  let s := A-L
  let r := L^3-A*n
  let k := r-L-4*s
  have hA : 0 < A := by omega
  have hs : 0 < s := by dsimp only [s]; omega
  have hAeq : A = L+s := by dsimp only [s]; ring
  have hrProd : r*n = A^3+L := by dsimp only [r]; nlinarith only [hNorm]
  have hr : 0 < r := by
    by_contra! hbad
    have hR := mul_nonpos_of_nonpos_of_nonneg hbad hn.le
    have hSum : 0 < A^3+L := by positivity
    linarith only [hR,hSum,hrProd]
  have hSparse : 3*s < L := by
    by_contra! hbad
    have hLin : 4*L ≤ 3*A := by dsimp only [s] at hbad; omega
    have hP := pow_le_pow_left₀ (show 0 ≤ 4*L by positivity) hLin 3
    have hH := mul_le_mul_of_nonneg_left hSize hA.le
    have hCube : 0 < A^3 := by positivity
    dsimp only [r] at hr
    nlinarith only [hP,hH,hr,hCube]
  have hrHi : r ≤ 2*A := by
    by_contra! hbad
    have hP := mul_le_mul_of_nonneg_right (show 2*A+1 ≤ r by omega) hn.le
    have hS := mul_le_mul_of_nonneg_left hSize hA.le
    nlinarith only [hP,hS,hrProd,hAn,hLA]
  have hkHi : k ≤ L-2*s := by dsimp only [k]; omega
  have hrEq : r = L^3-A*n := rfl
  have hElim : r*L^3 = A^4+A*L+r^2 := by linear_combination A*hrProd-r*hrEq
  have hA4 : (L+4*s)*L^3 ≤ A^4 := by
    rw [hAeq]
    have hpos : 0 ≤ 6*L^2*s^2+4*L*s^3+s^4 := by positivity
    nlinarith only [hpos]
  have hkProd : k*L^3 > 0 := by
    dsimp only [k]
    have hpos := mul_pos hA hL
    nlinarith only [hA4,hElim,hpos,sq_nonneg r]
  have hk : 0 < k := by
    have h := show 0*L^3 < k*L^3 by simpa only [zero_mul] using hkProd
    exact lt_of_mul_lt_mul_right h (pow_nonneg hL.le 3)
  have hRoot : cubic L s k = 0 := by
    unfold cubic
    dsimp only [s,k]
    linear_combination hElim
  have hkCube := deficit_lt_carry_cube hL hs hk hRoot
  have hkL := carry_times_L hs hk hSparse hkHi hRoot
  have hkLCub := pow_lt_pow_left₀ hkL (show 0 ≤ k*L by positivity) (by decide : 3 ≠ 0)
  have hkCS := mul_lt_mul_of_pos_right hkCube (pow_pos hL 3)
  have hL3 : L^3 < 1152000*s^5 := by
    have hp : s*L^3 < 1152000*s^5*s := by nlinarith only [hkLCub,hkCS]
    apply lt_of_mul_lt_mul_right _ hs.le
    nlinarith only [hp]
  have hAC : 3*A < 4*L := by omega
  have hAP := pow_lt_pow_left₀ hAC (show 0 ≤ 3*A by positivity) (by decide : 3 ≠ 0)
  have hs5 : 0 < s^5 := by positivity
  have hA3 : A^3 < 3000000*s^5 := by nlinarith only [hAP,hL3,hs5]
  have hExact : k*L^3 = (6*s^2+2)*L^2+(4*s^3+9*s+2*k)*L+s^4+(4*s+k)^2 := by
    unfold cubic at hRoot
    linarith only [hRoot]
  exact ⟨by have hNot := carry_ne_one hL hs hk hRoot; omega,
    hSparse,hkHi,hExact,hkCube,hkL,hL3,hA3⟩

/-- The second carry forces a square root of minus one modulo `L`. -/
theorem neg_one_square {n A L : ℕ} (hPrim : A.Coprime L)
    (hNorm : (n:ℤ)*((L:ℤ)^3-(A:ℤ)*n)=(A:ℤ)^3+L) : IsSquare (-1 : ZMod L) := by
  obtain ⟨u,v,hu⟩ := Nat.isCoprime_iff_coprime.mpr hPrim
  have hLZero : (L:ZMod L)=0 := (ZMod.natCast_eq_zero_iff L L).2 (dvd_refl L)
  have hInv := congrArg (fun z : ℤ => (z : ZMod L)) hu
  push_cast at hInv
  rw [hLZero,mul_zero,add_zero] at hInv
  have hNormZ := congrArg (fun z : ℤ => (z : ZMod L)) hNorm
  push_cast at hNormZ
  rw [hLZero] at hNormZ
  have hDiv : (A:ZMod L)*((n:ZMod L)^2+(A:ZMod L)^2)=0 := by linear_combination -hNormZ
  have hSum : (n:ZMod L)^2+(A:ZMod L)^2=0 := by
    linear_combination (u:ZMod L)*hDiv-((n:ZMod L)^2+(A:ZMod L)^2)*hInv
  have hSq : ((u:ZMod L)*(n:ZMod L))^2 = -1 := by
    linear_combination (u:ZMod L)^2*hSum-((u:ZMod L)*(A:ZMod L)+1)*hInv
  exact ⟨(u:ZMod L)*(n:ZMod L),by simpa only [pow_two] using hSq.symm⟩

/-- In the primitive unit chart, no prime factor of `L` is 3 modulo 4,
and the exponent of 2 in `L` is at most one. -/
theorem prime_restrictions {n A L : ℕ} (hPrim : A.Coprime L)
    (hNorm : (n:ℤ)*((L:ℤ)^3-(A:ℤ)*n)=(A:ℤ)^3+L) :
    (∀ p : ℕ, p.Prime → p∣L → p%4≠3) ∧ ¬4∣L := by
  have hSq := neg_one_square hPrim hNorm
  constructor
  · intro p hp hPL
    let : Fact p.Prime := ⟨hp⟩
    exact ZMod.exists_sq_eq_neg_one_iff.mp (ZMod.isSquare_neg_one_of_dvd hPL hSq)
  · intro hFour
    have hFalse : ¬IsSquare (-1 : ZMod 4) := by unfold IsSquare; decide +kernel
    exact hFalse (ZMod.isSquare_neg_one_of_dvd hFour hSq)

end A066023.PrimitiveSecondCarry

namespace OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1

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

private structure SecondCarry (n A L : ℕ) (s k : ℤ) : Prop where
  deficit : s = (A:ℤ)-L
  coordinate : k = (L:ℤ)^3-A*n-L-4*s
  lower : 2 ≤ k
  ratio : 3*s < (L:ℤ)
  upper : k ≤ (L:ℤ)-2*s
  cubic : k*(L:ℤ)^3=(6*s^2+2)*(L:ℤ)^2+(4*s^3+9*s+2*k)*L+s^4+(4*s+k)^2
  deficitBound : s < 144*k^3
  productBound : k*L < 20*s^2
  secondHeight : (L:ℤ)^3 < 1152000*s^5
  firstHeight : (A:ℤ)^3 < 3000000*s^5
  primeResidues : ∀ q : ℕ, q.Prime → q∣L → q%4≠3
  twoPower : ¬ 4∣L

/-- Small positive second carries leave an explicit finite deficit window. -/
def H1 : Prop :=
  ∀ (n m p e h A L : ℕ) (s k : ℤ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2 ≤ 2*n → 1 < shiftU n m → ¬(n+1).Prime → SecondCarry n A L s k →
    k ≤ 7 → s < 49392 → False

/-- Larger second carries retain the exact cubic and quintic deficit bounds. -/
def H2 : Prop :=
  ∀ (n m p e h A L : ℕ) (s k : ℤ), Chart n m p e h A L → Cofactor n m A L 1 →
    A^2 ≤ 2*n → 1 < shiftU n m → ¬(n+1).Prime → SecondCarry n A L s k →
    8 ≤ k → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R3_H2_R1_H2_R1.H3 := by
  intro smaller larger n m p e h A L chart cofactor hNear hFractional hComposite
  rcases chart with ⟨hn,hm,ht,hp,hCaps,hQF,hQL,hQU,hh,hL,hLA,hPrim,hHeight,hScaled,
    hProd,hLeft,hRight,hHom,hOrig⟩
  have hChart : Chart n m p e h A L :=
    ⟨hn,hm,ht,hp,hCaps,hQF,hQL,hQU,hh,hL,hLA,hPrim,hHeight,hScaled,
      hProd,hLeft,hRight,hHom,hOrig⟩
  rcases cofactor with ⟨hc,hCubic,hCH,hContent,hContentBound,hContentExclusion,
    hRemPos,hShiftDiv,hShiftBound,hUnram⟩
  have hCofactor : Cofactor n m A L 1 :=
    ⟨hc,hCubic,hCH,hContent,hContentBound,hContentExclusion,
      hRemPos,hShiftDiv,hShiftBound,hUnram⟩
  have hAn : A < n := by
    have ha := Nat.mul_le_mul_right A (show 1 ≤ h by omega)
    omega
  have hNorm : (n:ℤ)*((L:ℤ)^3-(A:ℤ)*n)=(A:ℤ)^3+L := by
    linear_combination -hCubic
  let s : ℤ := (A:ℤ)-L
  let k : ℤ := (L:ℤ)^3-A*n-L-4*s
  have hnZ : 0 < (n:ℤ) := by omega
  have hLZ : 0 < (L:ℤ) := by exact_mod_cast hL
  have hLAZ : (L:ℤ) < A := by exact_mod_cast hLA
  have hAnZ : (A:ℤ) < n := by exact_mod_cast hAn
  have hNearZ : (A:ℤ)^2 ≤ 2*(n:ℤ) := by exact_mod_cast hNear
  obtain ⟨hk,hr,hKhi,hEq,hsBound,hProdBound,hL3,hA3⟩ :=
    A066023.PrimitiveSecondCarry.unit_second_carry hnZ hLZ hLAZ hAnZ hNearZ hNorm
  obtain ⟨hPrimes,hFour⟩ := A066023.PrimitiveSecondCarry.prime_restrictions hPrim hNorm
  have hSecond : SecondCarry n A L s k :=
    ⟨rfl,rfl,hk,hr,hKhi,hEq,hsBound,hProdBound,hL3,hA3,hPrimes,hFour⟩
  by_cases hsmall : k ≤ 7
  · have hp := pow_le_pow_left₀ (show 0 ≤ k by omega) hsmall 3
    have hlimit : s < 49392 := by
      change s < 144*k^3 at hsBound
      nlinarith only [hp,hsBound]
    exact smaller n m p e h A L s k hChart hCofactor hNear hFractional hComposite
      hSecond hsmall hlimit
  · exact larger n m p e h A L s k hChart hCofactor hNear hFractional hComposite
      hSecond (by omega)

end OMA.R_oeis_a066023_R3_H2_R1_H2_R1_H3_R1
