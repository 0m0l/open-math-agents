import OMAReductions.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1

-- Credit: @mikkolaaks0
-- Write x = nt + A with A = t + d. In the proposed large range for n
-- the smaller root forces a short interval for t.

namespace CubicInterpolation

set_option maxHeartbeats 800000 in
private lemma trap {n L x d t : ℤ} (hL : 15 ≤ L) (hn : 3*L^3 ≤ n)
    (hd : d=L+1 ∨ d= -L) (hx : 2*x ≤ n^2)
    (he : x*(n^2-x)=n^3*L^2-L) (ht : x = (n+1)*t + d) :
    L^2 ≤ t ∧ t ≤ L^2+L := by
  have hl : 0 < L := by omega
  have h2 : 15*L ≤ L^2 := by nlinarith
  have h3 : 15*L^2 ≤ L^3 := by nlinarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have hn0 : 0 < n := by omega
  have hns : L < n^2 := by nlinarith
  have hx0 : n*L^2 ≤ x := by
    by_contra! h
    have hu : x+1 ≤ n*L^2 := by omega
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg n), he, sq_nonneg x, hns]
  constructor
  · by_contra! h
    have hv := mul_le_mul_of_nonneg_left (show t+1 ≤ L^2 by omega) (show 0 ≤ n+1 by omega)
    have hdu : d ≤ L+1 := by omega
    linarith
  · by_contra! h
    let B := L^2 + L
    have hb : n*B ≤ x := by
      have ht' : B < t := h
      have hB : B = L^2+L := rfl
      have hd' : -L ≤ d := by omega
      linarith [mul_le_mul_of_nonneg_left ht'.le hn0.le]
    have hb2 : B^2 < n*L := by
      have hl4 : 15*L^3 ≤ L^4 := by
        linarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ L^3 by positivity)]
      dsimp [B]
      linarith only [mul_le_mul_of_nonneg_right hn hl.le, hl4, h3, h2, hL]
    have hc := mul_nonneg (sub_nonneg.mpr hb)
      (show 0 ≤ n^2-x-n*B by omega)
    linarith only [hc, he, mul_lt_mul_of_pos_left hb2 (show 0 < n^2 by positivity),
      hl, show B*n^3 = (L^2+L)*n^3 by rfl]

-- The remainder s satisfying ns = A² - L is integral without choosing
-- a quotient. Its distance from t-L² cannot be strictly between 0 and 1.
private lemma coefficients {L t d : ℤ} (hL : 15 ≤ L)
    (ht : L^2 ≤ t) (ht' : t ≤ L^2+L) (hd : d=L+1 ∨ d= -L) :
    let D := (2*d+1)*t + d^2+d-L
    (L^2 < D ∧ D < 3*L^3) ∨ (L^2-3*L^3 < D ∧ D < 0) := by
  have h2 : 15*L ≤ L^2 := by nlinarith
  have h3 : 15*L^2 ≤ L^3 := by linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have a := mul_le_mul_of_nonneg_left ht (show 0 ≤ L by omega)
  have b := mul_le_mul_of_nonneg_left ht' (show 0 ≤ L by omega)
  rcases hd with rfl | rfl
  · left; constructor <;> linarith
  · right; constructor <;> linarith

end CubicInterpolation

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a066023_R3_H2_R2_H2_R1_H1_R1.H1 := by
  intro n L x d hL hd hsmall he hdvd
  by_contra! hn
  obtain ⟨t,ht⟩ := hdvd
  have ht0 : x = (n+1)*t+d := by linarith
  obtain ⟨hl,hu⟩ := CubicInterpolation.trap hL hn hd hsmall he ht0
  let A := t+d
  let s := n*(x-n*L^2-t^2)-2*t*A
  let D := (2*d+1)*t+d^2+d-L
  have hx : x = n*t+A := by dsimp [A]; linarith
  have hs : n*s = A^2-L := by
    dsimp only [s]
    linear_combination he + (x+n*t+A)*hx
  have hi : n^2*(s-(t-L^2)) = n*D-2*t*A-s := by
    dsimp only [D,s,A] at hx hs ⊢
    linear_combination n*hs + n*hx
  have h2 : 15*L ≤ L^2 := by nlinarith
  have h3 : 15*L^2 ≤ L^3 := by linarith [mul_le_mul_of_nonneg_right hL (sq_nonneg L)]
  have hn0 : 0 < n := by omega
  have hA : L ≤ A ∧ A ≤ 2*L^2 := by dsimp [A]; omega
  have ha2 : L < A^2 := by nlinarith [hA.1]
  have hs0 : 0 < s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hn0.le h]
  have hs1 : s ≤ A^2 := by nlinarith only [hs,hL,hs0,hn0]
  have hbound : 0 < 2*t*A+s ∧ 2*t*A+s < n*L^2 := by
    have hta : t*A ≤ (2*L^2)*(2*L^2) := by
      exact mul_le_mul (by omega) hA.2 (by omega) (by positivity)
    have hA2 : A^2 ≤ (2*L^2)^2 := by gcongr; omega; exact hA.2
    have hn' : 12*L^2 < n := by omega
    constructor
    · have : 0 < t := by omega
      have : 0 < A := by omega
      positivity
    · linarith only [hta,hA2,hs1,mul_lt_mul_of_pos_right hn' (show 0 < L^2 by positivity)]
  have cases : (L^2 < D ∧ D < 3*L^3) ∨ (L^2-3*L^3 < D ∧ D < 0) :=
    CubicInterpolation.coefficients hL hl hu hd
  have hn2 : 0 < n^2 := by positivity
  rcases cases with hp|hm
  · have u := mul_lt_mul_of_pos_left hp.1 hn0
    have v := mul_lt_mul_of_pos_left (hp.2.trans_le hn) hn0
    by_cases h : s ≤ t-L^2
    · linarith only [hi,u,hbound.2,mul_le_mul_of_nonneg_left h hn2.le]
    · linarith only [hi,v,hbound.1,mul_le_mul_of_nonneg_left (show t-L^2+1 ≤ s by omega) hn2.le]
  · have u := mul_lt_mul_of_pos_left (show L^2-n < D by omega) hn0
    have v := mul_neg_of_pos_of_neg hn0 hm.2
    by_cases h : t-L^2 ≤ s
    · linarith only [hi,v,hbound.1,mul_le_mul_of_nonneg_left h hn2.le]
    · linarith only [hi,u,hbound.2,mul_le_mul_of_nonneg_left (show s+1 ≤ t-L^2 by omega) hn2.le]
