import OMAReductions.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1
import Mathlib

namespace LittleMimir.A066023.Pair56Height

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def residual (n s K : ℤ) : ℤ :=
  n^5+(s^2-K-2*s+2)*n^4+(K-2*s+2)*n^3+
    (2*K*s-3*K-2*s+3)*n^2+(3-K-s)*n+K^2-3*K+s+1

private def drop (n s K : ℤ) : ℤ :=
  n^4-n^3-(2*s-3)*n^2+n-K-s^2+3

private def lowerDrop (n : ℤ) : ℤ := n^4-3*n^3-n^2-3*n

private theorem cyclo_pos {n : ℤ} (hn : 28 ≤ n) : 0 < cyclo n := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n=28+x := ⟨n-28,by omega,by ring⟩
  unfold cyclo
  ring_nf
  positivity

private theorem carry_coordinates {n m g u v c : ℤ} (hn : 28 ≤ n)
    (hN : n+1=g*u) (hM : m+1=g*v)
    (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(g^2*c)) :
    ∃ k b : ℤ, g^2*c=n*(g^2*k)-(n+1)^2 ∧
      m=(g*b-1)*n^2+g^2*k-n-1 := by
  let Y := n^2*m^2-(n-1)*m-(n^5-n^4+n^3-n^2+n-1)*g^2*c
  have hY : g^2*c+1=n*Y := by
    unfold Y cyclo at *
    linear_combination -hEq
  let k := u^2*Y-c*(n+2)
  have hk : c+u^2=n*k := by
    unfold k
    linear_combination u^2*hY+c*(g*u+n+1)*hN
  let K := g^2*k
  have hC : g^2*c=n*K-(n+1)^2 := by
    unfold K
    linear_combination g^2*hk+(g*u+n+1)*hN
  let X := m+n+1-K
  let T := -n^5+(K-1)*n^4-K*n^3+K*n^2-K*n-m^2+K-1
  have hMul : n*((1-n)*X-n^2*T)=0 := by
    unfold X T cyclo at *
    linear_combination hEq+(n^6-n^5+n^4-n^3+n^2-n+1)*hC
  have hX : (1-n)*X=n^2*T :=
    sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (by omega))
  let a := (n+1)*T+X
  have ha : X=n^2*a := by
    unfold a
    linear_combination (n+1)*hX
  let b := v+u-g*k-u*(n-1)*a
  have hb : a+1=g*b := by
    unfold b
    dsimp [X,K] at ha
    linear_combination -ha+hM+(1-(n-1)*a)*hN
  refine ⟨k,b,hC,?_⟩
  dsimp [X,K] at ha
  linear_combination ha+n^2*hb

private theorem cofactor_upper {n m K : ℤ} (hn : 28 ≤ n) (hm : n^2 < m) (hCube : m < n^3)
    (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(n*K-(n+1)^2)) :
    K < (n+1)^2+2 := by
  have hn0 : 0 < n := by omega
  have hm0 : 0 < m := (sq_nonneg n).trans_lt hm
  have hSecond : 0 < n*m-1 := by
    have hProd := mul_le_mul_of_nonneg_right (show 2 ≤ n by omega) hm0.le
    nlinarith only [hProd,hm0]
  have hFirst : 0 ≤ n^5+1 := by positivity
  have h_m1 : n^2*m+1 < n^5+1 := by
    nlinarith only [mul_lt_mul_of_pos_left hCube (sq_pos_of_pos hn0)]
  have h_m2 : n*m-1 ≤ n^4-1 := by
    nlinarith only [mul_le_mul_of_nonneg_left hCube.le hn0.le]
  have hProd := mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h_m1 h_m2
    (show 0 ≤ n^2*m+1 by positivity) (hSecond.trans_le h_m2)
  have hBracket : (n^5+1)*(n^4-1) <
      cyclo n*(n*((n+1)^2+2)-(n+1)^2) := by
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n=28+x := ⟨n-28,by omega,by ring⟩
    unfold cyclo
    rw [←sub_pos]
    ring_nf
    positivity
  by_contra! hK
  have hMargin : n*((n+1)^2+2)-(n+1)^2 ≤ n*K-(n+1)^2 :=
    sub_le_sub_right (mul_le_mul_of_nonneg_left hK hn0.le) _
  have hProdHi := mul_le_mul_of_nonneg_left hMargin (cyclo_pos hn).le
  linarith only [hEq,hProd,hProdHi,hBracket]

private theorem residual_zero {n m s K : ℤ} (hn : 28 ≤ n)
    (hm : m=(s-1)*n^2+K-n-1)
    (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(n*K-(n+1)^2)) :
    residual n s K=0 := by
  rw [hm] at hEq
  have hMul : n^3 * residual n s K=0 := by
    unfold residual cyclo at *
    linear_combination hEq
  exact (mul_eq_zero.mp hMul).resolve_left (pow_ne_zero _ (by omega))

private theorem diagonal_identity (n s : ℤ) :
    residual n s (s^2) =
      n^3*(n-s)^2+2*s^3*n^2+2*n^3*(n+1-s)+(-3*s^2-2*s+3)*n^2+
        (-s^2-s+3)*n+(s^4-3*s^2+s+1) := by
  unfold residual
  ring

private theorem diagonal_pos {n s : ℤ} (hn : 28 ≤ n) (hs : 2 ≤ s) (hS : s ≤ n+1) :
    0 < residual n s (s^2) := by
  have hN : 0 < n := by omega
  have hFirst : 0 ≤ n^3*(n-s)^2+2*n^3*(n+1-s) := by
    have : 0 ≤ n+1-s := by omega
    positivity
  have hMiddle : 0 ≤ (2*s^3-3*s^2-2*s+3)*n + (-s^2-s+3) := by
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n=28+x := ⟨n-28,by omega,by ring⟩
    obtain ⟨y,hy,rfl⟩ : ∃ y : ℤ, 0 ≤ y ∧ s=2+y := ⟨s-2,by omega,by ring⟩
    ring_nf
    positivity
  have hLast : 0 < s^4-3*s^2+s+1 := by
    obtain ⟨y,hy,rfl⟩ : ∃ y : ℤ, 0 ≤ y ∧ s=2+y := ⟨s-2,by omega,by ring⟩
    ring_nf
    positivity
  rw [diagonal_identity]
  nlinarith only [hFirst,hLast,mul_nonneg hMiddle hN.le]

private theorem diagonal_upper {n s : ℤ}
    (hn : 28 ≤ n) (hs : 2 ≤ s) (hS : s ≤ n+1) :
    residual n s (s^2) < 3*n*lowerDrop n := by
  let upper := n^2*(2*(n+1)^3+n)+2*n^3*(n+1)+(n+1)^4+n+2
  have hn0 : 0 < n := by omega
  have hs0 : 0 < s := by omega
  have hShift : 0 ≤ n+1-s := by omega
  have hTop0 : n*(n-s)^2+2*s^3 ≤ 2*(n+1)^3+n := by
    have hFact : 2*(n+1)^3+n-(n*(n-s)^2+2*s^3) =
        (n+1-s)*(n^2+(3*s+5)*n+2*s^2+2*s+2) := by ring
    rw [←sub_nonneg,hFact]
    positivity
  have hTop := mul_le_mul_of_nonneg_left hTop0 (sq_nonneg n)
  have hCub := mul_le_mul_of_nonneg_left (sub_le_self (n+1) hs0.le)
    (show 0 ≤ 2*n^3 by positivity)
  have h4 := pow_le_pow_left₀ hs0.le hS 4
  have hNeg1 : -3*s^2-2*s+3 ≤ 0 := by nlinarith only [hs,sq_nonneg s]
  have hNeg2 : -s^2-s+3 ≤ 0 := by
    have := mul_nonneg (show 0 ≤ s-2 by omega) hs0.le
    nlinarith only [this,hs]
  have hUpper : residual n s (s^2) ≤ upper := by
    rw [diagonal_identity]
    dsimp [upper]
    nlinarith only [hTop,hCub,h4,hS,mul_nonpos_of_nonpos_of_nonneg hNeg1 (sq_nonneg n),
      mul_nonpos_of_nonpos_of_nonneg hNeg2 hn0.le,sq_nonneg s]
  have hSharp : upper < 3*n*lowerDrop n := by
    dsimp [upper]
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n=28+x := ⟨n-28,by omega,by ring⟩
    unfold lowerDrop
    rw [←sub_pos]
    ring_nf
    positivity
  exact hUpper.trans_lt hSharp

private theorem drop_lower {n s K : ℤ}
    (hn : 28 ≤ n) (hs : 2 ≤ s) (hS : s ≤ n+1) (hK : K ≤ (n+1)^2) :
    0 < lowerDrop n ∧ lowerDrop n < drop n s K := by
  have hBase : 0 < lowerDrop n := by
    obtain ⟨x,hx,rfl⟩ : ∃ x : ℤ, 0 ≤ x ∧ n=28+x := ⟨n-28,by omega,by ring⟩
    unfold lowerDrop
    ring_nf
    positivity
  have h2 := pow_le_pow_left₀ (show 0 ≤ s by omega) hS 2
  have hUpper := mul_le_mul_of_nonneg_right (show 2*s-3 ≤ 2*n-1 by omega) (sq_nonneg n)
  unfold drop lowerDrop
  exact ⟨hBase,by nlinarith only [h2,hK,hUpper]⟩

/-- Exact coordinates with a small positive gap between the cofactor index
and the square of the shifted numerator index. -/
theorem bounded_coordinates {n m g u v c : ℤ}
    (hn : 28 ≤ n) (hg : 0 < g) (_hu : 0 < u)
    (hN : n+1=g*u) (hM : m+1=g*v) (hm : n^2 < m) (hCube : m < n^3)
    (hc : 0 < c) (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(g^2*c))
    (hg2 : 2 ≤ g) :
    ∃ k b : ℤ, g^2*c=n*(g^2*k)-(n+1)^2 ∧
      m=(g*b-1)*n^2+g^2*k-n-1 ∧ 1 ≤ b ∧ b ≤ u ∧
      b^2 < k ∧ k ≤ u^2 ∧ g^2*(k-b^2) < 3*n := by
  obtain ⟨k,b,hC,hmChart⟩ := carry_coordinates hn hN hM hEq
  let K := g^2*k
  let s := g*b
  change g^2*c=n*K-(n+1)^2 at hC
  change m=(s-1)*n^2+K-n-1 at hmChart
  have hScaled : (n^2*m+1)*(n*m-1)=cyclo n*(n*K-(n+1)^2) := by rwa [←hC]
  have hN0 : 0 < n := by omega
  have hK0 : 0 < K := by
    have hp : 0 < g^2*c := by positivity
    by_contra! h
    nlinarith only [hC,hp,mul_nonpos_of_nonneg_of_nonpos hN0.le h,sq_nonneg (n+1)]
  have hK : K ≤ (n+1)^2 := by
    have hUpper := cofactor_upper hn hm hCube hScaled
    have hUeq : (n+1)^2=g^2*u^2 := by rw [hN]; ring
    rw [hUeq] at hUpper ⊢
    by_contra! h
    dsimp [K] at h hUpper
    have hk : u^2 < k := by
      by_contra! hb
      exact (not_le_of_gt h) (mul_le_mul_of_nonneg_left hb (sq_nonneg g))
    have hL := mul_le_mul_of_nonneg_left (show u^2+1 ≤ k by omega) (sq_nonneg g)
    have hs : 2 ≤ g^2 := by
      nlinarith only [hg2,mul_nonneg hg.le (show 0 ≤ g-2 by omega)]
    nlinarith only [hUpper,hL,hs]
  have hs : 2 ≤ s := by
    have hb : 0 < b := by
      by_contra! h
      have hS0 : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le h
      have hp := mul_nonpos_of_nonpos_of_nonneg hS0 (sq_nonneg n)
      nlinarith only [hmChart,hm,hK,hp,mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
    exact hg2.trans (le_mul_of_one_le_right hg.le (by omega : 1 ≤ b))
  have hS : s ≤ n+1 := by
    by_contra! h
    have hb : u < b := by
      by_contra! hb
      rw [hN] at h
      exact (not_le_of_gt h) (mul_le_mul_of_nonneg_left hb hg.le)
    have hh := mul_le_mul_of_nonneg_left (show u+1 ≤ b by omega) hg.le
    have hBig : n+3 ≤ s := by dsimp [s]; nlinarith only [hN,hh,hg2]
    have hProd := mul_le_mul_of_nonneg_right hBig (sq_nonneg n)
    nlinarith only [hmChart,hCube,hK0,hProd,mul_nonneg hN0.le (show 0 ≤ n-1 by omega)]
  have hz := residual_zero hn hmChart hScaled
  have hSplit : residual n s (s^2) = (K-s^2)*drop n s K := by
    unfold residual drop at *
    linear_combination hz
  have ⟨hBase,hD⟩ := drop_lower hn hs hS hK
  have hD0 := hBase.trans hD
  have hZ := diagonal_pos hn hs hS
  rw [hSplit] at hZ
  have hDiff := (mul_pos_iff_of_pos_right hD0).mp hZ
  have hUpper := diagonal_upper hn hs hS
  rw [hSplit] at hUpper
  have hMove := mul_lt_mul_of_pos_left hD (show 0 < 3*n by positivity)
  have hDiffHi := lt_of_mul_lt_mul_right (hUpper.trans hMove) hD0.le
  have hGap : K-s^2=g^2*(k-b^2) := by dsimp [K,s]; ring
  rw [hGap] at hDiff hDiffHi
  have hInt := (mul_pos_iff_of_pos_left (sq_pos_of_pos hg)).mp hDiff
  have hbPos : 1 ≤ b := by
    by_contra! h
    have hZ : s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg.le (by omega)
    omega
  have hbCap : b ≤ u := by
    apply le_of_mul_le_mul_left _ hg
    rw [←hN]
    exact hS
  have hkCap : k ≤ u^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hg)
    rw [show g^2*u^2=(n+1)^2 by rw [hN]; ring]
    exact hK
  exact ⟨k,b,hC,hmChart,hbPos,hbCap,by omega,hkCap,hDiffHi⟩

/-- The pure fractional 5/6 cover stays below a quadratic base height in its
reduced shifted denominator. The proof uses no finite base census. -/
theorem base_below_three_shift_square {n m g u v c : ℤ}
    (hn : 28 ≤ n) (hg : 0 < g) (hu : 0 < u)
    (hN : n+1=g*u) (hM : m+1=g*v) (hm : n^2 < m) (hCube : m < n^3)
    (hc : 0 < c) (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(g^2*c)) :
    n < 3*u^2 := by
  by_cases hg2 : 2 ≤ g
  swap
  · have hg1 : g=1 := by omega
    rw [hg1,one_mul] at hN
    nlinarith only [hN,hu,mul_nonneg (show 0 ≤ u-1 by omega) hu.le]
  obtain ⟨k,b,_,_,_,_,hDiff,_,hDiffHi⟩ := bounded_coordinates hn hg hu hN hM hm hCube hc hEq hg2
  have hSep : g^2 ≤ g^2*(k-b^2) := le_mul_of_one_le_right (sq_nonneg g) (by omega)
  have hG : g^2 < 3*(g*u) := by
    nlinarith only [hSep,hDiffHi,hN]
  have hG3 : g < 3*u := by
    apply lt_of_mul_lt_mul_left _ hg.le
    nlinarith only [hG]
  nlinarith only [hN,mul_lt_mul_of_pos_right hG3 hu]

/-- A finite divisor condition for the common shift in the 5/6 chart. -/
theorem common_shift_divides {n m g u c k b : ℤ} (hn : 28 ≤ n) (hg : 0 < g)
    (hN : n+1=g*u) (hC : g^2*c=n*(g^2*k)-(n+1)^2)
    (hm : m=(g*b-1)*n^2+g^2*k-n-1)
    (hEq : (n^2*m+1)*(n*m-1)=cyclo n*(g^2*c)) :
    g ∣ b^2+5*b*u-u^2-7*k := by
  have hScale : (n^2*m+1)*(n*m-1)=cyclo n*(n*(g^2*k)-(n+1)^2) := by rwa [←hC]
  have hz := residual_zero hn hm hScale
  rw [show n=g*u-1 by omega] at hz
  let Z := (b^2-k)*u^4*g^3+(u^5-2*b*u^4+(-4*b^2+5*k)*u^3+2*k*b*u^2)*g^2+
    (-3*u^4+6*b*u^3+(6*b^2-12*k)*u^2-4*k*b*u+k^2)*g+
    4*u^3-8*b*u^2+(-4*b^2+12*k)*u+2*k*b
  have ha : g^2*(b^2+5*b*u-u^2-7*k+g*Z)=0 := by
    unfold residual at hz
    dsimp [Z]
    linear_combination hz
  have hb := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero _ hg.ne')
  exact ⟨-Z,by linear_combination hb⟩

end LittleMimir.A066023.Pair56Height

open scoped BigOperators

namespace OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1

private def cyclo (n : ℤ) : ℤ := n^6-n^5+n^4-n^3+n^2-n+1

private def witness (n u v : ℤ) (i : Fin 7) : ℤ :=
  ![v,v-u,v+(n-1)*u,(n^2-n+1)*u-v,(n^3-n^2+n-1)*u+v,n^2*v-(n-1)*u,n*v-u] i

private def scaled (n m : ℤ) (i : Fin 7) : ℤ :=
  ![m+1,m-n,m+n^2,n^3-m,n^4+m,n^2*m+1,n*m-1] i

private def orientation (i : Fin 7) : ℤ := if i.val=3 ∨ i.val=6 then -1 else 1

private def supportNorm (k : ℕ) (j : ℤ) : ℤ :=
  match k with
  | 1 => 16807*j^6-16807*j^5+7203*j^4-1715*j^3+245*j^2-21*j+1
  | 2 => 2401*j^6-2401*j^5+1029*j^4-245*j^3+49*j^2+7*j+1
  | 3 => 343*j^6-343*j^5+147*j^4+49*j^3+119*j^2+21*j+1
  | 4 => 49*j^6-49*j^5+49*j^4+231*j^3+161*j^2+7*j+1
  | 5 => 7*j^6-7*j^5+63*j^4+245*j^3+175*j^2-21*j+1
  | 6 => j^6-j^5+57*j^4+139*j^3+253*j^2-29*j+1
  | 7 => j^6+245*j^4+2499*j^2+7
  | _ => 1

private def support (q : Fin 7 → ℤ) : Finset (Fin 7) :=
  Finset.univ.filter fun i => q i ≠ 1

private def chart (n m g u v c : ℤ) (q : Fin 7 → ℤ) : Prop :=
  28≤n ∧ 0<g ∧ n+1=g*u ∧ m+1=g*v ∧
  29≤u ∧ u<v ∧ v<(n^2-n+1)*u ∧
  (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ cyclo n → (p:ℤ)^e < 2*n^4) ∧
  IsCoprime u v ∧ IsCoprime u (g*cyclo n) ∧ IsCoprime (7:ℤ) (g*cyclo n) ∧
  (∀ p : ℕ, p.Prime → (p:ℤ) ∣ u → p%14=1) ∧
  u∣cyclo m ∧ cyclo n∣v*cyclo m ∧
  (∀ i, 0<q i) ∧ (∀ i, q i∣witness n u v i) ∧ (∏ i, q i)=cyclo n ∧
  (∀ i k, i≠k → IsCoprime (q i) (witness n u v k)) ∧
  0<c ∧ (∏ i ∈ support q, witness n u v i)=cyclo n*c ∧ IsCoprime u c ∧
  ((g*v)^(support q).card ≡ 7*(∏ i ∈ support q, orientation i)*g^(support q).card*c [ZMOD u]) ∧
  u∣supportNorm (support q).card ((∏ i ∈ support q, orientation i)*g^(support q).card*c)

private def pairData (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i j : Fin 7) : Prop :=
  chart n m g u v c q ∧ support q={i,j} ∧ i.val < j.val ∧ 4 ≤ j.val ∧
  n^2 < m ∧ m < n^3 ∧ 1 < q i ∧ 1 < q j ∧ q i*q j=cyclo n ∧ IsCoprime (q i) (q j) ∧
  (Int.gcd (cyclo n) (witness n u v i) : ℤ)=q i ∧
  (Int.gcd (cyclo n) (witness n u v j) : ℤ)=q j ∧
  scaled n m i*scaled n m j=cyclo n*(g^2*c) ∧
  (∃ a b : ℤ, 0 < a ∧ 0 < b ∧ witness n u v i=q i*a ∧ witness n u v j=q j*b ∧
    c=a*b ∧ IsCoprime (q i) b ∧ IsCoprime (q j) a)

private def indexed56 (n m g u c : ℤ) : Prop :=
  ∃ k b : ℤ, g^2*c=n*(g^2*k)-(n+1)^2 ∧
    m=(g*b-1)*n^2+g^2*k-n-1 ∧ 1 ≤ b ∧ b ≤ u ∧
    b^2 < k ∧ k ≤ u^2 ∧ g^2*(k-b^2) < 3*n ∧
    g ∣ b^2+5*b*u-u^2-7*k

/-- The four low pairings with label 5, and the 4/5 pair, retaining their
precise square residue. -/
def H1 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ) (i : Fin 7), pairData n m g u v c q i 5 →
    4*n^2 < 3*m → n^2 ∣ scaled n m i-(g^2*c)*(1-n) → False

/-- The 5/6 pairing with a quadratic height bound and, for a nontrivial
common shift, an exact bounded cofactor index and divisor relation. -/
def H2 : Prop :=
  ∀ (n m g u v c : ℤ) (q : Fin 7 → ℤ), pairData n m g u v c q 5 6 →
    4*n^2 < 3*m → n^2 ∣ scaled n m 6-(g^2*c)*(1-n) →
    n < 3*u^2 → (2 ≤ g → indexed56 n m g u c) → False

theorem main : H1 → H2 → OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1.H1
  intro n m g u v c q i j hp hFive hHeight hResidue
  change pairData n m g u v c q i j at hp
  have hPair := hp
  rcases hPair with ⟨hChart,_,hOrder,_,hm,hCube,_,_,_,_,_,_,hScale,_⟩
  rcases hChart with ⟨hn,hg,hN,hM,hu,_,_,_,_,_,_,_,_,_,_,_,_,_,hc,_,_,_⟩
  rcases hFive with hi | hj
  · have hi5 : i=(5:Fin 7) := Fin.ext hi
    subst i
    have hJlt : j.val < 7 := j.isLt
    have hj6 : j=(6:Fin 7) := Fin.ext (by omega)
    subst j
    change (n^2*m+1)*(n*m-1)=cyclo n*(g^2*c) at hScale
    have hResidue6 : (n^2 : ℤ) ∣ scaled n m 6-(g^2*c)*(1-n) :=
      hResidue 6 (Or.inr rfl) (by decide)
    have hu0 : 0 < u := by omega
    have hb := LittleMimir.A066023.Pair56Height.base_below_three_shift_square
      hn hg hu0 hN hM hm hCube hc hScale
    apply h2 n m g u v c q hp hHeight hResidue6 hb
    intro hg2
    obtain ⟨k,b,hC,hM',hbPos,hbCap,hkLow,hkCap,hNarrow⟩ :=
      LittleMimir.A066023.Pair56Height.bounded_coordinates hn hg hu0 hN hM hm hCube hc hScale hg2
    have hDiv := LittleMimir.A066023.Pair56Height.common_shift_divides hn hg hN hC hM' hScale
    exact ⟨k,b,hC,hM',hbPos,hbCap,hkLow,hkCap,hNarrow,hDiv⟩
  · have hj5 : j=(5:Fin 7) := Fin.ext hj
    subst j
    have hiNe : i.val ≠ 5 := by omega
    exact h1 n m g u v c q i hp hHeight (hResidue i (Or.inl rfl) hiNe)

end OMA.R_oeis_a066023_R1_H2_R1_H1_R1_H1_R1_H1_R1
